//! Every formula within an edit cost of φ, level by level, as the reference
//! that the tests of [`super::edits`] compare with.
//!
//! Formulas are trees as they are written, with a negation kept as a sign on
//! what it negates, so `!!a` is `a`, and with the operands of `&`, `|`, and
//! `<->` unordered. One *move* changes a tree at one place:
//!
//! - add or take away a negation, for 1;
//! - put another atom, or another operator of as many operands, in place of
//!   one, for 1;
//! - add or take away an `X`, `F`, or `G`, for 1;
//! - add or take away a two-operand operator together with one operand that
//!   is an atom, for 2. A constant of φ goes in the same way, and no move
//!   writes one.
//!
//! The *edit cost* of a formula is the least sum of moves that turns φ into
//! it. A cost is the number of symbols added, taken away, and replaced, so a
//! larger operand costs its size. Every formula over the atoms without
//! constants has a cost, and finitely many have each one. [`Ball::grow`]
//! lists those of the next cost.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::dag::{Dag, Node, Ref};
use super::edits::{commutes, means, Op, BINARY, UNARY};
use crate::ltl::{BinaryOp, Formula, Node as Ltl, UnaryOp};

/// The formulas around one φ, by cost.
#[derive(Debug)]
pub struct Ball {
    names: Vec<Arc<str>>,
    nodes: Vec<(Op, Ref, Ref)>,
    index: HashMap<(Op, Ref, Ref), Ref>,
    /// Per node, its meaning in `dag`.
    meaning: Vec<Ref>,
    dag: Dag,
    shared: HashMap<Node, Ref>,
    /// The trees first reached at each cost.
    levels: Vec<Vec<Ref>>,
    seen: HashSet<Ref>,
}

impl Ball {
    /// The ball of cost 0 around `phi`, for formulas over `names`, which
    /// have the atoms of `phi`.
    pub fn new(phi: &Formula, names: &[Arc<str>]) -> Result<Self, String> {
        let mut ball = Ball {
            names: names.to_vec(),
            nodes: Vec::new(),
            index: HashMap::new(),
            meaning: Vec::new(),
            dag: Dag::default(),
            shared: HashMap::new(),
            levels: Vec::new(),
            seen: HashSet::new(),
        };
        let root = ball.read(phi)?;
        ball.levels.push(vec![root]);
        ball.seen.insert(root);
        Ok(ball)
    }

    /// The trees of cost `cost`, once grown.
    pub fn level(&self, cost: usize) -> &[Ref] {
        &self.levels[cost]
    }

    /// The graph that [`Ball::meaning`] refers to.
    pub fn dag(&self) -> &Dag {
        &self.dag
    }

    /// What `tree` means. Trees that differ only in how they spell an
    /// operator can share it.
    pub fn meaning(&self, tree: Ref) -> Ref {
        self.meaning[tree.index()].flip(tree.negated())
    }

    /// `tree` as a formula.
    pub fn formula(&self, tree: Ref) -> Formula {
        let (op, a, b) = self.nodes[tree.index()];
        let bare = match op {
            Op::True if tree.negated() => return Formula::ff(),
            Op::True => return Formula::tt(),
            Op::Atom(i) => Formula::atom(&self.names[i as usize]),
            Op::Unary(op) => Formula::unary(op, self.formula(a)),
            Op::Binary(op) => Formula::binary(op, self.formula(a), self.formula(b)),
        };
        match tree.negated() {
            true => Formula::unary(UnaryOp::Not, bare),
            false => bare,
        }
    }

    /// Lists the trees of the next cost, and stops early, with false, once
    /// the ball has `most` trees or `late` says so.
    pub fn grow(&mut self, most: usize, mut late: impl FnMut() -> bool) -> bool {
        let cost = self.levels.len();
        let mut level = Vec::new();
        let mut out = Vec::new();
        let mut whole = true;
        'from: for by in [1, 2] {
            let Some(from) = cost.checked_sub(by) else {
                continue;
            };
            for i in 0..self.levels[from].len() {
                if i % 64 == 0 && (self.seen.len() > most || late()) {
                    whole = false;
                    break 'from;
                }
                out.clear();
                self.moves(self.levels[from][i], by, &mut out);
                level.extend(out.iter().copied().filter(|&t| self.seen.insert(t)));
            }
        }
        self.levels.push(level);
        whole
    }

    /// The results of one move of cost `by` anywhere in `tree`.
    fn moves(&mut self, tree: Ref, by: usize, out: &mut Vec<Ref>) {
        let (op, a, b) = self.nodes[tree.index()];
        let sign = tree.negated();
        let bare = tree.flip(sign);
        if by == 1 {
            out.push(tree.flip(true));
            for above in UNARY {
                out.push(self.node(Op::Unary(above), tree, tree));
                if sign {
                    out.push(self.node(Op::Unary(above), bare, bare).flip(true));
                }
            }
        } else {
            for atom in 0..self.names.len() {
                let leaf = self.atom(atom);
                for above in BINARY {
                    for (under, flip) in [(tree, false), (bare, true)] {
                        if flip && !sign {
                            continue;
                        }
                        out.push(self.binary(above, under, leaf).flip(flip));
                        if !commutes(above) {
                            out.push(self.binary(above, leaf, under).flip(flip));
                        }
                    }
                }
            }
        }
        match op {
            Op::True => {}
            Op::Atom(i) if by == 1 => {
                for other in (0..self.names.len()).filter(|&o| o != i as usize) {
                    out.push(self.atom(other).flip(sign));
                }
            }
            Op::Atom(_) => {}
            Op::Unary(op) => {
                if by == 1 {
                    out.push(a.flip(sign));
                    for other in UNARY.into_iter().filter(|&o| o != op) {
                        out.push(self.node(Op::Unary(other), a, a).flip(sign));
                    }
                }
                let at = out.len();
                self.moves(a, by, out);
                for tree in &mut out[at..] {
                    *tree = self.node(Op::Unary(op), *tree, *tree).flip(sign);
                }
            }
            Op::Binary(op) => {
                if by == 1 {
                    for other in BINARY.into_iter().filter(|&o| o != op) {
                        out.push(self.binary(other, a, b).flip(sign));
                        if commutes(op) && !commutes(other) {
                            out.push(self.binary(other, b, a).flip(sign));
                        }
                    }
                } else {
                    for (stays, goes) in [(a, b), (b, a)] {
                        let leaf = match self.nodes[goes.index()].0 {
                            Op::True => true,
                            Op::Atom(_) => !goes.negated(),
                            _ => false,
                        };
                        if leaf {
                            out.push(stays.flip(sign));
                        }
                    }
                }
                let at = out.len();
                self.moves(a, by, out);
                for tree in &mut out[at..] {
                    *tree = self.binary(op, *tree, b).flip(sign);
                }
                let at = out.len();
                self.moves(b, by, out);
                for tree in &mut out[at..] {
                    *tree = self.binary(op, a, *tree).flip(sign);
                }
            }
        }
    }

    fn atom(&mut self, i: usize) -> Ref {
        let none = Ref::new(0);
        self.node(Op::Atom(i as u8), none, none)
    }

    fn binary(&mut self, op: BinaryOp, a: Ref, b: Ref) -> Ref {
        match commutes(op) && b < a {
            true => self.node(Op::Binary(op), b, a),
            false => self.node(Op::Binary(op), a, b),
        }
    }

    /// The tree with `op` over `a`, and `b` when it has two operands.
    fn node(&mut self, op: Op, a: Ref, b: Ref) -> Ref {
        if let Some(&tree) = self.index.get(&(op, a, b)) {
            return tree;
        }
        let of = |t: Ref| self.meaning[t.index()].flip(t.negated());
        let none = Ref::new(0);
        let (node, flip) = match op {
            Op::True | Op::Atom(_) => means(op, none, none),
            _ => means(op, of(a), of(b)),
        };
        let dag = &mut self.dag;
        let at = *self.shared.entry(node).or_insert_with(|| dag.push(node));
        self.meaning.push(at.flip(flip));
        self.nodes.push((op, a, b));
        let tree = Ref::new(self.nodes.len() - 1);
        self.index.insert((op, a, b), tree);
        tree
    }

    /// `formula` as a tree of this ball.
    pub fn read(&mut self, formula: &Formula) -> Result<Ref, String> {
        let none = Ref::new(0);
        Ok(match formula.node() {
            Ltl::True => self.node(Op::True, none, none),
            Ltl::False => self.node(Op::True, none, none).flip(true),
            Ltl::Atom(name) => {
                let i = (self.names.iter().position(|a| a == name))
                    .ok_or_else(|| format!("unknown atom {name}"))?;
                u8::try_from(i).map_err(|_| "more than 256 atoms")?;
                self.atom(i)
            }
            Ltl::Unary(UnaryOp::Not, a) => self.read(a)?.flip(true),
            Ltl::Unary(op, a) => {
                let a = self.read(a)?;
                self.node(Op::Unary(*op), a, a)
            }
            Ltl::Binary(op, a, b) => {
                let (a, b) = (self.read(a)?, self.read(b)?);
                self.binary(*op, a, b)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::search::Rng;

    fn names() -> Vec<Arc<str>> {
        ["a", "b", "c"].map(Arc::from).to_vec()
    }

    /// The texts of each level up to `cost` around `phi`.
    fn levels(phi: &str, names: &[Arc<str>], cost: usize) -> Vec<HashSet<String>> {
        let mut ball = Ball::new(&phi.parse().unwrap(), names).unwrap();
        for _ in 0..cost {
            assert!(ball.grow(usize::MAX, || false));
        }
        (0..=cost)
            .map(|c| {
                ball.level(c)
                    .iter()
                    .map(|&t| ball.formula(t).to_string())
                    .collect()
            })
            .collect()
    }

    fn set(texts: &[&str]) -> HashSet<String> {
        (texts.iter())
            .map(|t| t.parse::<Formula>().unwrap().to_string())
            .collect()
    }

    #[test]
    fn one_move_from_a_small_formula() {
        let one = levels("F a", &names()[..2], 1).remove(1);
        let want = [
            "!F a", "F !a", "F b", "a", "X a", "G a", "X F a", "F F a", "G F a", "F X a", "F G a",
        ];
        assert_eq!(one, set(&want));
    }

    #[test]
    fn operands_of_and_are_unordered_and_those_of_until_are_not() {
        let names = &names()[..2];
        let one = levels("a & b", names, 1).remove(1);
        assert!(!one.contains("b & a"));
        for text in ["a U b", "b U a", "a -> b", "b -> a", "a | b"] {
            assert_eq!(one.intersection(&set(&[text])).count(), 1, "{text}");
        }
        // Neither the atoms nor the operands can trade places in one move.
        let near = levels("a U b", names, 2);
        assert!(near[2].contains("b U a") && !near[1].contains("b U a"));
        assert!(near[2].contains("a") && near[2].contains("b"));
        // A constant of φ goes as an atom does, and a negated atom costs 3.
        assert!(levels("a | false", names, 2)[2].contains("a"));
        assert!(!levels("a | !b", names, 2)[2].contains("a"));
    }

    /// Replaces atoms and operators of `size` at random.
    fn random(rng: &mut Rng, size: usize) -> Formula {
        let formula = match size {
            0 | 1 => Formula::atom(["a", "b"][rng.below(2)]),
            2 => Formula::unary(UNARY[rng.below(3)], random(rng, 1)),
            _ => Formula::binary(BINARY[rng.below(7)], random(rng, 1), random(rng, size - 2)),
        };
        match rng.below(3) {
            0 => Formula::unary(UnaryOp::Not, formula),
            _ => formula,
        }
    }

    /// Every move has an inverse of the same cost, so the costs from φ to ψ
    /// and back are equal.
    #[test]
    fn the_cost_is_symmetric() {
        let names = &names()[..2];
        let mut rng = Rng::new(3);
        for _ in 0..12 {
            let phi = random(&mut rng, 4);
            let mut ball = Ball::new(&phi, names).unwrap();
            ball.grow(usize::MAX, || false);
            ball.grow(usize::MAX, || false);
            for cost in 1..=2 {
                let psi = ball.level(cost)[rng.below(ball.level(cost).len())];
                let psi = ball.formula(psi);
                let mut back = Ball::new(&psi, names).unwrap();
                let found = (0..=cost).find(|_| {
                    let goal = back.read(&phi).unwrap();
                    back.seen.contains(&goal) || !back.grow(usize::MAX, || false)
                });
                assert_eq!(found, Some(cost), "{phi} and {psi}");
            }
        }
    }

    #[test]
    fn a_tree_means_what_its_formula_means() {
        let mut rng = Rng::new(9);
        let mut ball = Ball::new(&"a U (b -> X c)".parse().unwrap(), &names()).unwrap();
        ball.grow(usize::MAX, || false);
        let atoms: Vec<u64> = (0..3)
            .map(|_| (0..64).fold(0, |w, i| w | (rng.below(2) as u64) << i))
            .collect();
        let shape = crate::exact::words::Shape::Lanes { start: 5 };
        let value = |dag: &Dag, r| crate::exact::words::evaluate(dag, r, shape, &atoms);
        for &tree in ball.level(1) {
            let mut dag = Dag::default();
            let alone = dag.add(&ball.formula(tree), &names()).unwrap();
            let shared = value(ball.dag(), ball.meaning(tree));
            assert_eq!(value(&dag, alone), shared, "{}", ball.formula(tree));
        }
    }

    #[test]
    fn a_limit_leaves_the_level_short() {
        let mut ball = Ball::new(&"a".parse().unwrap(), &names()).unwrap();
        assert!(!ball.grow(usize::MAX, || true));
        assert!(!ball.grow(0, || false));
    }
}
