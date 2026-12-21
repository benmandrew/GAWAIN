//! Formulas as a shared graph with signed edges.
//!
//! A [`Ref`] names a node and whether it is negated, so negation costs
//! nothing and a formula and its negation share one node. Every operator of
//! [`crate::ltl`] reduces to the ones here: `G a` is `!F !a`, `a R b` is
//! `!(!a U !b)`, and `a | b` is `!(!a & !b)`.

use std::sync::Arc;

use crate::ltl::{BinaryOp, Formula, Node as Ltl, UnaryOp};

/// A node of a [`Dag`] and its sign: the node's index, shifted left by one,
/// with the low bit set for its negation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Ref(u32);

impl Ref {
    /// The node at `index`, unnegated.
    pub fn new(index: usize) -> Self {
        Ref(u32::try_from(index << 1).expect("fewer than 2^31 nodes"))
    }

    /// The node's index.
    pub fn index(self) -> usize {
        (self.0 >> 1) as usize
    }

    /// Whether the reference negates its node.
    pub fn negated(self) -> bool {
        self.0 & 1 == 1
    }

    /// The reference, negated once more when `flip` is true.
    pub fn flip(self, flip: bool) -> Self {
        Ref(self.0 ^ u32::from(flip))
    }

    /// All ones when negated, else zero: the mask to xor a value with.
    pub(super) fn sign(self) -> u64 {
        (u64::from(self.0 & 1)).wrapping_neg()
    }
}

/// A node. Children come earlier in the [`Dag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Node {
    /// The constant true.
    True,
    /// An atom, by its index.
    Atom(u8),
    /// Conjunction.
    And(Ref, Ref),
    /// Equivalence.
    Iff(Ref, Ref),
    /// Next; weak at the end of a finite word.
    Next(Ref),
    /// Eventually.
    Eventually(Ref),
    /// Strong until.
    Until(Ref, Ref),
    /// Weak until.
    WeakUntil(Ref, Ref),
}

impl Node {
    /// The node with each child replaced.
    pub(super) fn map(self, mut f: impl FnMut(Ref) -> Ref) -> Node {
        match self {
            Node::True | Node::Atom(_) => self,
            Node::And(a, b) => Node::And(f(a), f(b)),
            Node::Iff(a, b) => Node::Iff(f(a), f(b)),
            Node::Next(a) => Node::Next(f(a)),
            Node::Eventually(a) => Node::Eventually(f(a)),
            Node::Until(a, b) => Node::Until(f(a), f(b)),
            Node::WeakUntil(a, b) => Node::WeakUntil(f(a), f(b)),
        }
    }
}

/// A formula graph in topological order.
#[derive(Clone, Debug, Default)]
pub struct Dag {
    nodes: Vec<Node>,
}

impl Dag {
    /// Adds `node` without looking for an equal one.
    pub fn push(&mut self, node: Node) -> Ref {
        self.nodes.push(node);
        Ref::new(self.nodes.len() - 1)
    }

    /// Adds `node`, or finds the equal one already there. The search is
    /// linear, for graphs of a question's size.
    pub(super) fn share(&mut self, node: Node) -> Ref {
        match self.nodes.iter().position(|n| *n == node) {
            Some(i) => Ref::new(i),
            None => self.push(node),
        }
    }

    /// The nodes, children before parents.
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    /// Copies `node`, whose children are in `self`, and all under it into
    /// `out`. `copied` lists the nodes copied so far, and is short, since a
    /// question has few nodes.
    pub(super) fn excerpt(&self, node: Node, out: &mut Dag, copied: &mut Vec<(usize, Ref)>) -> Ref {
        let node = node.map(|child| {
            let i = child.index();
            let at = match copied.iter().find(|(j, _)| *j == i) {
                Some(&(_, at)) => at,
                None => {
                    let at = self.excerpt(self.nodes[i], out, copied);
                    copied.push((i, at));
                    at
                }
            };
            at.flip(child.negated())
        });
        out.share(node)
    }

    /// Adds `formula`, reading each atom as its index in `atoms`. Fails on
    /// an atom that is not there.
    pub fn add(&mut self, formula: &Formula, atoms: &[Arc<str>]) -> Result<Ref, String> {
        let node = match formula.node() {
            Ltl::True => return Ok(self.push(Node::True)),
            Ltl::False => return Ok(self.push(Node::True).flip(true)),
            Ltl::Atom(name) => {
                let i = (atoms.iter().position(|a| a == name))
                    .ok_or_else(|| format!("unknown atom {name}"))?;
                Node::Atom(u8::try_from(i).map_err(|_| "more than 256 atoms")?)
            }
            Ltl::Unary(op, child) => {
                let a = self.add(child, atoms)?;
                match op {
                    UnaryOp::Not => return Ok(a.flip(true)),
                    UnaryOp::Next => Node::Next(a),
                    UnaryOp::Eventually => Node::Eventually(a),
                    UnaryOp::Globally => {
                        return Ok(self.push(Node::Eventually(a.flip(true))).flip(true))
                    }
                }
            }
            Ltl::Binary(op, lhs, rhs) => {
                let a = self.add(lhs, atoms)?;
                let b = self.add(rhs, atoms)?;
                let (na, nb) = (a.flip(true), b.flip(true));
                match op {
                    BinaryOp::And => Node::And(a, b),
                    BinaryOp::Or => return Ok(self.push(Node::And(na, nb)).flip(true)),
                    BinaryOp::Implies => return Ok(self.push(Node::And(a, nb)).flip(true)),
                    BinaryOp::Iff => Node::Iff(a, b),
                    BinaryOp::Until => Node::Until(a, b),
                    BinaryOp::WeakUntil => Node::WeakUntil(a, b),
                    BinaryOp::Release => return Ok(self.push(Node::Until(na, nb)).flip(true)),
                }
            }
        };
        Ok(self.push(node))
    }

    /// The formula at `r`, with negation pushed inwards where the operator
    /// has a dual of the same size, so it has no more non-negation nodes
    /// than the graph's tree.
    pub fn formula(&self, r: Ref, atoms: &[Arc<str>]) -> Formula {
        use BinaryOp::{And, Iff, Implies, Or, Release, Until, WeakUntil};
        let neg = r.negated();
        let go = |c: Ref, flip: bool| self.formula(c.flip(flip), atoms);
        let un = |op, c| Formula::unary(op, c);
        let not = |f, yes| if yes { un(UnaryOp::Not, f) } else { f };
        let bin = |op, a, b| Formula::binary(op, a, b);
        match self.nodes[r.index()] {
            Node::True if neg => Formula::ff(),
            Node::True => Formula::tt(),
            Node::Atom(i) => not(Formula::atom(&atoms[i as usize]), neg),
            Node::And(a, b) if neg => {
                let (a, b) = (go(a, true), go(b, true));
                // An implication has one negation less.
                match (a.node(), b.node()) {
                    (Ltl::Unary(UnaryOp::Not, a), _) => bin(Implies, a.clone(), b),
                    (_, Ltl::Unary(UnaryOp::Not, b)) => bin(Implies, b.clone(), a),
                    _ => bin(Or, a, b),
                }
            }
            Node::And(a, b) => bin(And, go(a, false), go(b, false)),
            Node::Iff(a, b) => bin(Iff, go(a, neg), go(b, false)),
            // Not pushed inwards: the two differ at the end of a finite word.
            Node::Next(a) => not(un(UnaryOp::Next, go(a, false)), neg),
            Node::Eventually(a) if neg => un(UnaryOp::Globally, go(a, true)),
            Node::Eventually(a) => un(UnaryOp::Eventually, go(a, false)),
            Node::Until(a, b) if neg => bin(Release, go(a, true), go(b, true)),
            Node::Until(a, b) => bin(Until, go(a, false), go(b, false)),
            Node::WeakUntil(a, b) => not(bin(WeakUntil, go(a, false), go(b, false)), neg),
        }
    }
}
