//! The formulas at each edit cost from φ that hold on given runs, without
//! listing the others.
//!
//! Formulas are trees with negations as signs, and the *edit cost* of a
//! formula is the least sum of the moves of `src/exact/ball.rs` that turns φ into
//! it ("Edit cost" in `docs/dev/exact.md`).
//!
//! An edit of a tree is an edit of each operand, with the operator kept,
//! replaced, or taken away, or something put above it. So the formulas of
//! cost c follow from the edits of the subtrees at lower costs, and the edits
//! of a subtree that mean the same need only one entry ([`Edits::store`]).
//! The formulas of the cost asked for are not stored. Each is evaluated on
//! runs of M from the values of its parts, and only one that holds on all of
//! them is built ([`Edits::holding`]).

use std::collections::hash_map::DefaultHasher;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use super::dag::{Dag, Node, Ref};
use super::families::{self, ways, Families, Need, Ways};
use super::implies::Implies;
use super::words::{Shape, Word};
use crate::ltl::{BinaryOp, Formula, Node as Ltl, UnaryOp};

/// What a node of a tree is written as.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Op {
    True,
    Atom(u8),
    Unary(UnaryOp),
    Binary(BinaryOp),
}

pub(super) const UNARY: [UnaryOp; 3] = [UnaryOp::Next, UnaryOp::Eventually, UnaryOp::Globally];

pub(super) const BINARY: [BinaryOp; 7] = [
    BinaryOp::And,
    BinaryOp::Or,
    BinaryOp::Implies,
    BinaryOp::Iff,
    BinaryOp::Until,
    BinaryOp::WeakUntil,
    BinaryOp::Release,
];

/// The kinds of edit: what is written at its root, with a negation or not.
const OPS: [Option<Op>; 11] = {
    let mut ops = [None; 11];
    let mut i = 0;
    while i < 10 {
        ops[i + 1] = Some(match i {
            0..3 => Op::Unary(UNARY[i]),
            _ => Op::Binary(BINARY[i - 3]),
        });
        i += 1;
    }
    ops
};
const KINDS: usize = 2 * OPS.len();

/// The place of an edit with `op` and `sign` among the kinds.
fn kind(op: Option<Op>, sign: bool) -> usize {
    let op = match op {
        None => 0,
        Some(Op::Unary(op)) => 1 + UNARY.iter().position(|&o| o == op).expect("listed"),
        Some(Op::Binary(op)) => 4 + BINARY.iter().position(|&o| o == op).expect("listed"),
        Some(Op::True | Op::Atom(_)) => unreachable!("an edit is made of parts"),
    };
    2 * op + usize::from(sign)
}

pub(super) fn commutes(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::And | BinaryOp::Or | BinaryOp::Iff)
}

/// `op` over operands that mean `a` and `b`, as a graph node and whether it
/// is negated. An operator with fewer operands ignores the others.
pub(super) fn means(op: Op, a: Ref, b: Ref) -> (Node, bool) {
    let (na, nb) = (a.flip(true), b.flip(true));
    let both = |a: Ref, b: Ref| Node::And(a.min(b), a.max(b));
    match op {
        Op::True => (Node::True, false),
        Op::Atom(i) => (Node::Atom(i), false),
        Op::Unary(UnaryOp::Not) => unreachable!("a negation is a sign"),
        Op::Unary(UnaryOp::Next) => (Node::Next(a), false),
        Op::Unary(UnaryOp::Eventually) => (Node::Eventually(a), false),
        Op::Unary(UnaryOp::Globally) => (Node::Eventually(na), true),
        Op::Binary(BinaryOp::And) => (both(a, b), false),
        Op::Binary(BinaryOp::Or) => (both(na, nb), true),
        Op::Binary(BinaryOp::Implies) => (both(a, nb), true),
        Op::Binary(BinaryOp::Iff) => (Node::Iff(a.min(b), a.max(b)), false),
        Op::Binary(BinaryOp::Until) => (Node::Until(a, b), false),
        Op::Binary(BinaryOp::WeakUntil) => (Node::WeakUntil(a, b), false),
        Op::Binary(BinaryOp::Release) => (Node::Until(na, nb), true),
    }
}

/// A formula: how it is written, and what it means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elem {
    /// Its tree, for [`Edits::formula`].
    pub tree: Ref,
    /// Its node in [`Edits::dag`].
    pub means: Ref,
}

impl Elem {
    fn flip(self, flip: bool) -> Self {
        Elem {
            tree: self.tree.flip(flip),
            means: self.means.flip(flip),
        }
    }
}

/// A formula still to be built: `op` over `a` and `b`, or `a` itself, and
/// whether a negation is written above it.
#[derive(Clone, Copy, Debug)]
struct Make {
    op: Option<Op>,
    a: Elem,
    b: Elem,
    sign: bool,
}

/// The edits of one subtree of φ, by cost.
#[derive(Debug, Default)]
struct Sub {
    op: Option<Op>,
    sign: bool,
    kids: Vec<usize>,
    /// The cost of taking it away together with the operator above it.
    drop: usize,
    /// As φ has it.
    own: Option<Elem>,
    /// Those not written as a negation.
    plain: Vec<Vec<Elem>>,
    /// What is under the negation of the others.
    under: Vec<Vec<Elem>>,
    /// All of them, one per meaning.
    all: Vec<Vec<Elem>>,
    seen: [HashSet<Ref>; 3],
}

/// The most runs whose values are kept for every stored formula.
const RUNS: usize = 32;

/// The most stored formulas with one print that a new one is compared with.
const TRIES: usize = 8;

/// The most formulas asked whether they imply an edit at one place.
const HOLES: usize = 128;

/// Stands for the edited subtree in the nodes above it.
const HOLE: usize = (u32::MAX >> 1) as usize;

/// Where a listing of one cost goes on.
#[derive(Debug, Default)]
pub struct Cursor {
    /// The subtrees done, and the rows done of the next one.
    at: usize,
    rows: usize,
    /// Formulas looked at so far.
    pub looked: usize,
    /// Whether every formula was looked at.
    pub whole: bool,
}

/// The graph of meanings, with the values of the stored ones.
#[derive(Debug, Default)]
struct Graph {
    dag: Dag,
    shared: HashMap<Node, Ref>,
    /// Per node, the first stored one that means the same, if it is stored
    /// itself.
    class: Vec<Option<Ref>>,
    /// Per node, where its values start, when it has any.
    slot: Vec<u32>,
    /// Per node with values, those on the bank and then those on the runs.
    values: Vec<u64>,
    /// Sample words.
    bank: Vec<(Shape, Vec<u64>)>,
    /// Runs of M.
    runs: Vec<(Shape, Vec<u64>)>,
}

impl Graph {
    fn node(&mut self, node: Node) -> Ref {
        if let Some(&r) = self.shared.get(&node) {
            return r;
        }
        let r = self.dag.push(node);
        self.shared.insert(node, r);
        self.class.push(None);
        self.slot.push(u32::MAX);
        r
    }

    /// Adds the values of node `i`, whose children have theirs.
    fn fill(&mut self, i: usize) {
        let node = self.dag.nodes()[i];
        let at = self.values.len();
        for (k, (shape, atoms)) in self.bank.iter().chain(&self.runs).enumerate() {
            let value = shape.apply(node, atoms, |r| self.value(r, k));
            self.values.push(value);
        }
        self.slot[i] = (at / self.width()) as u32;
    }

    fn width(&self) -> usize {
        self.bank.len() + self.runs.len()
    }

    /// Word `k` of the bank and the runs.
    fn word(&self, k: usize) -> &(Shape, Vec<u64>) {
        match k.checked_sub(self.bank.len()) {
            Some(run) => &self.runs[run],
            None => &self.bank[k],
        }
    }

    /// The value on word `k` of a formula that has its values.
    fn value(&self, r: Ref, k: usize) -> u64 {
        let mask = self.word(k).0.mask();
        self.values[self.slot[r.index()] as usize * self.width() + k] ^ (r.sign() & mask)
    }

    /// The value of any formula on word `k`.
    fn compute(&self, r: Ref, k: usize) -> u64 {
        if self.slot[r.index()] != u32::MAX {
            return self.value(r, k);
        }
        let (shape, atoms) = self.word(k);
        let node = self.dag.nodes()[r.index()];
        shape.apply(node, atoms, |c| self.compute(c, k)) ^ (r.sign() & shape.mask())
    }

    /// Whether a sample word has `a` and not `b` at some position.
    fn apart(&self, a: Ref, b: Ref) -> bool {
        (0..self.bank.len()).any(|k| self.compute(a, k) & !self.compute(b, k) != 0)
    }

    /// The values of `r` on the bank, and whether they are negated so that
    /// a formula and its negation agree.
    fn print(&self, r: Ref) -> (u64, bool) {
        let sign = self.value(r, 0) & 1 == 1;
        let mut hash = DefaultHasher::new();
        (0..self.bank.len()).for_each(|k| self.value(r.flip(sign), k).hash(&mut hash));
        (hash.finish(), sign)
    }
}

/// The formulas around one φ, by cost.
#[derive(Debug)]
pub struct Edits {
    names: Vec<Arc<str>>,
    /// Per tree node, its operator and operands.
    trees: Vec<(Op, Ref, Ref)>,
    /// Per tree node, its symbols.
    sizes: Vec<u32>,
    graph: Graph,
    /// The stored classes, by their values on the bank.
    buckets: HashMap<u64, Vec<Ref>>,
    implies: Implies,
    /// The subtrees of φ, operands first, φ last. The one before them is an
    /// atom of any name, from which an operand put in grows.
    subs: Vec<Sub>,
    /// The costs stored.
    stored: usize,
    /// What a known formula asks of an edit of a subtree to imply φ with it.
    contexts: HashMap<(usize, Ref), Ways>,
    /// What a formula asks of the parts of a kind of edit to imply it, or
    /// its negation.
    edges: HashMap<(Ref, usize, bool), Ways>,
}

impl Edits {
    /// The formulas around `phi` over `names`, which have the atoms of `phi`.
    /// `bank` has sample words, over which `implies` decides.
    pub fn new(
        phi: &Formula,
        names: &[Arc<str>],
        implies: Implies,
        bank: Vec<(Shape, Vec<u64>)>,
    ) -> Result<Self, String> {
        u8::try_from(names.len()).map_err(|_| "more than 255 atoms")?;
        let mut edits = Edits {
            names: names.to_vec(),
            trees: Vec::new(),
            sizes: Vec::new(),
            graph: Graph {
                bank,
                ..Graph::default()
            },
            buckets: HashMap::new(),
            implies,
            subs: vec![Sub::default()],
            stored: 0,
            contexts: HashMap::new(),
            edges: HashMap::new(),
        };
        let none = edits.build(Op::True, None);
        let mut atoms = Vec::new();
        for i in 0..names.len() {
            atoms.push(edits.build(Op::Atom(i as u8), Some((none, none))));
        }
        let fresh = &mut edits.subs[0];
        fresh.seen[0].extend(atoms.iter().map(|a| a.means));
        fresh.seen[2].extend(atoms.iter().map(|a| a.means));
        fresh.plain.push(atoms.clone());
        fresh.under.push(Vec::new());
        fresh.all.push(atoms);
        edits.read(phi, none)?;
        edits.stored = 1;
        Ok(edits)
    }

    /// Adds the subtrees of `formula`, and returns the last.
    fn read(&mut self, formula: &Formula, none: Elem) -> Result<usize, String> {
        let (op, sign, kids) = match formula.node() {
            Ltl::True => (Op::True, false, vec![]),
            Ltl::False => (Op::True, true, vec![]),
            Ltl::Atom(name) => {
                let i = (self.names.iter().position(|a| a == name))
                    .ok_or_else(|| format!("unknown atom {name}"))?;
                (Op::Atom(i as u8), false, vec![])
            }
            Ltl::Unary(UnaryOp::Not, a) => {
                let at = self.read(a, none)?;
                let sub = &mut self.subs[at];
                sub.sign = !sub.sign;
                let own = sub.own.expect("read").flip(true);
                self.own(at, own);
                return Ok(at);
            }
            Ltl::Unary(op, a) => (Op::Unary(*op), false, vec![self.read(a, none)?]),
            Ltl::Binary(op, a, b) => {
                let kids = vec![self.read(a, none)?, self.read(b, none)?];
                (Op::Binary(*op), false, kids)
            }
        };
        let own = |i: usize| {
            kids.get(i)
                .map_or(none, |&k| self.subs[k].own.expect("read"))
        };
        let (a, b) = (own(0), own(1));
        let built = self.build(op, Some((a, b)));
        self.subs.push(Sub {
            op: Some(op),
            sign,
            kids,
            ..Sub::default()
        });
        let at = self.subs.len() - 1;
        self.own(at, built.flip(sign));
        Ok(at)
    }

    /// Sets what subtree `at` is in φ, its only formula of cost 0.
    fn own(&mut self, at: usize, own: Elem) {
        let drop = 2 + self.reduce(at, false);
        let sub = &mut self.subs[at];
        sub.drop = drop;
        sub.own = Some(own);
        let bare = own.flip(sub.sign);
        sub.seen = Default::default();
        sub.seen[usize::from(sub.sign)].insert(bare.means);
        sub.seen[2].insert(own.means);
        sub.all = vec![vec![own]];
        sub.plain = vec![if sub.sign { vec![] } else { vec![bare] }];
        sub.under = vec![if sub.sign { vec![bare] } else { vec![] }];
    }

    /// The cost of turning subtree `at`, negated when `flip`, into an atom
    /// or a constant, which can be taken away with the operator above it.
    fn reduce(&self, at: usize, flip: bool) -> usize {
        let sub = &self.subs[at];
        let sign = sub.sign != flip;
        match (sub.op.expect("a subtree of φ"), &sub.kids[..]) {
            (Op::Atom(_), _) => usize::from(sign),
            (Op::Unary(_), &[a]) => 1 + self.reduce(a, sign),
            (Op::Binary(_), &[a, b]) => {
                let keep = |stays, goes: usize| self.reduce(stays, sign) + self.subs[goes].drop;
                keep(a, b).min(keep(b, a))
            }
            _ => 0,
        }
    }

    /// The graph that the meanings refer to.
    pub fn dag(&self) -> &Dag {
        &self.graph.dag
    }

    /// The atom at index `i`.
    pub fn atom(&self, i: u8) -> Ref {
        self.subs[0].all[0][i as usize].means
    }

    /// φ.
    pub fn phi(&self) -> Elem {
        self.subs[self.subs.len() - 1].own.expect("read")
    }

    /// The symbols of `tree`, with one for each negation.
    pub fn size(&self, tree: Ref) -> u32 {
        size(&self.sizes, tree)
    }

    /// `tree` as a formula.
    pub fn formula(&self, tree: Ref) -> Formula {
        let (op, a, b) = self.trees[tree.index()];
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

    /// Takes other sample words, and the first of `known` as the runs that
    /// [`Edits::holding`] looks at.
    pub fn follow(&mut self, bank: Vec<(Shape, Vec<u64>)>, known: &[Word]) {
        let graph = &mut self.graph;
        graph.bank = bank;
        graph.runs = (known.iter().filter_map(Word::packed).take(RUNS)).collect();
        graph.values.clear();
        self.buckets.clear();
        for i in 0..graph.slot.len() {
            if graph.slot[i] != u32::MAX {
                graph.fill(i);
                let (print, sign) = graph.print(Ref::new(i));
                (self.buckets.entry(print).or_default()).push(Ref::new(i).flip(sign));
            }
        }
    }

    /// The values of `r` at the first position of each sample word.
    pub fn print(&self, r: Ref) -> Vec<u64> {
        // Eight words give eight bits, so eight machine words fill one.
        let first = |k| self.graph.compute(r, k) & 0x0101_0101_0101_0101;
        (0..self.graph.bank.len().div_ceil(8))
            .map(|i| (0..8).fold(0, |all, j| all | first(8 * i + j) << j))
            .collect()
    }

    /// Whether `a` is proved to imply `b` ([`Implies::below`]).
    pub fn below(&mut self, a: Ref, b: Ref) -> bool {
        let Edits { graph, implies, .. } = self;
        implies.below(&graph.dag, a, b, &|a, b| graph.apart(a, b))
    }

    /// The same, for larger questions ([`Implies::proved`]).
    pub fn proved(&mut self, a: Ref, b: Ref) -> bool {
        self.implies.proved(&self.graph.dag, a, b)
    }

    /// A word on which all of `goal` holds ([`Implies::word`]).
    pub fn word(&mut self, goal: &[Ref]) -> Option<Option<Word>> {
        self.implies.word(&self.graph.dag, goal)
    }

    fn tree(&mut self, op: Op, a: Ref, b: Ref) -> Ref {
        let under = match op {
            Op::True | Op::Atom(_) => 0,
            Op::Unary(_) => self.size(a),
            Op::Binary(_) => self.size(a) + self.size(b),
        };
        self.sizes.push(1 + under);
        self.trees.push((op, a, b));
        Ref::new(self.trees.len() - 1)
    }

    /// `op` over stored operands, stored. Its meaning is the first stored
    /// one that is equivalent.
    fn build(&mut self, op: Op, kids: Option<(Elem, Elem)>) -> Elem {
        let none = Ref::new(0);
        let (a, b) = kids.map_or((none, none), |(a, b)| (a.means, b.means));
        let (ta, tb) = kids.map_or((none, none), |(a, b)| (a.tree, b.tree));
        let means = self.stored_class(op, a, b);
        Elem {
            tree: self.tree(op, ta, tb),
            means,
        }
    }

    fn stored_class(&mut self, op: Op, a: Ref, b: Ref) -> Ref {
        let (node, flip) = means(op, a, b);
        let graph = &mut self.graph;
        let r = graph.node(node);
        if let Some(class) = graph.class[r.index()] {
            return class.flip(flip);
        }
        graph.fill(r.index());
        // A formula and its negation have one entry.
        let (print, sign) = graph.print(r);
        let bucket = self.buckets.entry(print).or_default();
        let same = (bucket.iter().copied().take(TRIES))
            .find(|&old| self.implies.same(&graph.dag, old, r.flip(sign)));
        let class = match same {
            Some(old) => {
                graph.values.truncate(graph.values.len() - graph.width());
                graph.slot[r.index()] = u32::MAX;
                old.flip(sign)
            }
            None => {
                bucket.push(r.flip(sign));
                r
            }
        };
        graph.class[r.index()] = Some(class);
        class.flip(flip)
    }

    /// Calls `out` on every edit of cost `cost` of subtree `at`, given the
    /// edits of lower costs. One edit of an operand alone, with the rest
    /// kept, is left out.
    fn produce(subs: &[Sub], at: usize, cost: usize, mut out: impl FnMut(&[Make])) {
        let sub = &subs[at];
        let fresh = &subs[0];
        let mut row: Vec<Make> = Vec::new();
        let take = |a: Elem, sign| Make {
            op: None,
            a,
            b: a,
            sign,
        };
        let below = cost - 1;
        // A negation more or less.
        row.extend(sub.plain[below].iter().map(|&y| take(y, true)));
        row.extend(sub.under[below].iter().map(|&y| take(y, false)));
        // Something above.
        for op in UNARY {
            let op = Some(Op::Unary(op));
            let make = |sign| move |&a: &Elem| Make { op, a, b: a, sign };
            row.extend(sub.all[below].iter().map(make(false)));
            row.extend(sub.under[below].iter().map(make(true)));
        }
        out(&row);
        for i in 0..below {
            for (sign, from) in [(false, &sub.all[i]), (true, &sub.under[i])] {
                for &a in from {
                    pairs(a, &fresh.all[below - 1 - i], sign, &BINARY, true, &mut row);
                    out(&row);
                }
            }
        }
        let Some(op) = sub.op else {
            return;
        };
        let sign = sub.sign;
        match (op, &sub.kids[..]) {
            (Op::Atom(i), _) if cost == 1 => {
                let others = fresh.all[0].iter().enumerate();
                row.clear();
                row.extend((others.filter(|o| o.0 != i as usize)).map(|(_, &a)| take(a, sign)));
                out(&row);
            }
            (Op::Unary(op), &[kid]) => {
                let kid = &subs[kid];
                row.clear();
                row.extend(kid.plain[below].iter().map(|&y| take(y, sign)));
                row.extend(kid.under[below].iter().map(|&y| take(y, !sign)));
                for other in UNARY.into_iter().filter(|&o| o != op) {
                    row.extend(kid.all[below].iter().map(|&a| Make {
                        op: Some(Op::Unary(other)),
                        a,
                        b: a,
                        sign,
                    }));
                }
                out(&row);
            }
            (Op::Binary(op), &[l, r]) => {
                for (stays, goes) in [(l, r), (r, l)] {
                    if let Some(left) = cost.checked_sub(subs[goes].drop) {
                        let stays = &subs[stays];
                        row.clear();
                        row.extend(stays.plain[left].iter().map(|&y| take(y, sign)));
                        row.extend(stays.under[left].iter().map(|&y| take(y, !sign)));
                        out(&row);
                    }
                }
                let (l, r) = (&subs[l], &subs[r]);
                for i in 1..cost {
                    for &a in &l.all[i] {
                        pairs(a, &r.all[cost - i], sign, &[op], false, &mut row);
                        out(&row);
                    }
                }
                // Another operator, for 1. An operator that commutes has no
                // order of operands, so trading places takes one on the way.
                let near: Vec<BinaryOp> = BINARY.into_iter().filter(|&o| o != op).collect();
                let turned: Vec<BinaryOp> =
                    (BINARY.into_iter()).filter(|&o| !commutes(o)).collect();
                let turn = if commutes(op) { 1 } else { 2 };
                for i in 0..=below {
                    for &a in &l.all[i] {
                        pairs(a, &r.all[below - i], sign, &near, false, &mut row);
                        out(&row);
                    }
                }
                let Some(left) = cost.checked_sub(turn) else {
                    return;
                };
                for i in 0..=left {
                    for &b in &r.all[i] {
                        pairs(b, &l.all[left - i], sign, &turned, false, &mut row);
                        out(&row);
                    }
                }
            }
            _ => {}
        }
    }

    /// Stores the edits of every subtree at the next cost. Stops early, with
    /// false, once the graph has `most` formulas or `late` says so, and then
    /// nothing more can be asked.
    pub fn store(&mut self, most: usize, mut late: impl FnMut() -> bool) -> bool {
        let cost = self.stored;
        for at in 0..self.subs.len() {
            let mut made: Vec<Make> = Vec::new();
            Self::produce(&self.subs, at, cost, |row| made.extend(row));
            let sub = &self.subs[at];
            // One operand edited, the rest kept.
            let kids: Vec<&Sub> = sub.kids.iter().map(|&k| &self.subs[k]).collect();
            for (side, kid) in kids.iter().enumerate() {
                made.extend(kid.all[cost].iter().map(|&x| {
                    let own = |i: usize| kids.get(i).map_or(x, |k| k.own.expect("read"));
                    let (a, b) = if side == 0 { (x, own(1)) } else { (own(0), x) };
                    let (op, sign) = (sub.op, sub.sign);
                    Make { op, a, b, sign }
                }));
            }
            let mut lists: [Vec<Elem>; 3] = Default::default();
            let mut places: [HashMap<Ref, usize>; 3] = Default::default();
            for (i, make) in made.into_iter().enumerate() {
                if i % 1024 == 0 && (self.graph.dag.nodes().len() > most || late()) {
                    return false;
                }
                let bare = match make.op {
                    None => make.a,
                    Some(op) => self.build(op, Some((make.a, make.b))),
                };
                let sub = &mut self.subs[at];
                for (list, elem) in [(usize::from(make.sign), bare), (2, bare.flip(make.sign))] {
                    if sub.seen[list].insert(elem.means) {
                        places[list].insert(elem.means, lists[list].len());
                        lists[list].push(elem);
                    } else if let Some(&i) = places[list].get(&elem.means) {
                        // The shortest way to write it at this cost.
                        let old = &mut lists[list][i];
                        if size(&self.sizes, elem.tree) < size(&self.sizes, old.tree) {
                            *old = elem;
                        }
                    }
                }
            }
            let sub = &mut self.subs[at];
            let [plain, under, all] = lists;
            sub.plain.push(plain);
            sub.under.push(under);
            sub.all.push(all);
        }
        self.stored += 1;
        true
    }

    /// Formulas of the next cost that hold on the runs followed and that
    /// none of `known` is seen to imply, from `cursor` on. Returns once there
    /// are `room` of them, at the end, or when `late` says so.
    pub fn holding(
        &mut self,
        cursor: &mut Cursor,
        room: usize,
        known: &[Ref],
        mut late: impl FnMut() -> bool,
    ) -> Vec<Elem> {
        let cost = self.stored;
        let mut order: Vec<usize> = (0..self.graph.runs.len()).collect();
        let mut found: Vec<(usize, Make)> = Vec::new();
        let paths = self.paths();
        let hole = Ref::new(HOLE);
        let mut stop = false;
        for (at, path) in paths.iter().enumerate().skip(cursor.at + 1) {
            let above: Vec<(Node, bool)> = (path.iter())
                .map(|&(up, side)| {
                    let sub = &self.subs[up];
                    let own = |i: usize| match sub.kids.get(i) {
                        Some(&k) if i != side => self.subs[k].own.expect("read").means,
                        _ => hole,
                    };
                    let (node, flip) = means(sub.op.expect("read"), own(0), own(1));
                    (node, flip != sub.sign)
                })
                .collect();
            let mut families = self.families(at, &above, known);
            let Edits {
                graph,
                implies,
                subs,
                ..
            } = self;
            let graph = &*graph;
            let words = 0..graph.bank.len();
            let asked: Vec<(Ref, Vec<u64>)> = (families.asked().iter())
                .map(|&r| (r, words.clone().map(|k| graph.compute(r, k)).collect()))
                .collect();
            let mut below = |i: usize, part: Ref| {
                let (r, values) = &asked[i];
                (values.iter().enumerate()).all(|(k, v)| v & !graph.value(part, k) == 0)
                    && implies.below(&graph.dag, *r, part, &|a, b| graph.apart(a, b))
            };
            let mut row_at = 0;
            Self::produce(subs, at, cost, |row| {
                row_at += 1;
                if stop || row_at <= cursor.rows {
                    return;
                }
                if found.len() >= room || late() {
                    stop = true;
                    return;
                }
                cursor.rows = row_at;
                cursor.looked += row.len();
                for &make in row {
                    let (node, flip) = match make.op {
                        None => (None, make.sign),
                        Some(op) => {
                            let (node, flip) = means(op, make.a.means, make.b.means);
                            (Some(node), flip != make.sign)
                        }
                    };
                    let fails = |&run: &usize| {
                        let (shape, atoms) = &graph.runs[run];
                        let (k, mask) = (graph.bank.len() + run, shape.mask());
                        let sign = |flip: bool| if flip { mask } else { 0 };
                        let mut x = match node {
                            None => graph.value(make.a.means, k),
                            Some(node) => shape.apply(node, atoms, |r| graph.value(r, k)),
                        } ^ sign(flip);
                        for &(node, flip) in &above {
                            x = sign(flip)
                                ^ shape.apply(node, atoms, |r| match r.index() {
                                    HOLE => x ^ (r.sign() & mask),
                                    _ => graph.value(r, k),
                                });
                        }
                        x & 1 == 0
                    };
                    if let Some(i) = order.iter().position(fails) {
                        order[..=i].rotate_right(1);
                    } else if !families.implied(
                        kind(make.op, make.sign),
                        make.a.means,
                        make.b.means,
                        &mut below,
                    ) {
                        found.push((at, make));
                    }
                }
            });
            if stop {
                break;
            }
            (cursor.at, cursor.rows) = (at, 0);
        }
        cursor.whole = !stop;
        let mut places: HashMap<Ref, usize> = HashMap::new();
        let mut out: Vec<Elem> = Vec::new();
        for (at, make) in found {
            let mut elem = match make.op {
                None => make.a,
                Some(op) => self.raw(op, make.a, make.b),
            }
            .flip(make.sign);
            for &(up, side) in &paths[at] {
                let sub = &self.subs[up];
                let (op, sign) = (sub.op.expect("read"), sub.sign);
                let own = |i: usize| match sub.kids.get(i) {
                    Some(&k) if i != side => self.subs[k].own.expect("read"),
                    _ => elem,
                };
                let (a, b) = (own(0), own(1));
                elem = self.raw(op, a, b).flip(sign);
            }
            let i = *places.entry(elem.means).or_insert(out.len());
            match out.get_mut(i) {
                None => out.push(elem),
                Some(old) if size(&self.sizes, elem.tree) < size(&self.sizes, old.tree) => {
                    *old = elem;
                }
                Some(_) => {}
            }
        }
        out
    }

    /// The families of edits of subtree `at`, below `above`, innermost
    /// first, that `known` are seen to imply.
    fn families(&mut self, at: usize, above: &[(Node, bool)], known: &[Ref]) -> Families {
        let Edits {
            graph,
            implies,
            contexts,
            edges,
            ..
        } = self;
        let graph = &*graph;
        let semantics = implies.semantics();
        let mut below = |a: Ref, b: Ref| implies.below(&graph.dag, a, b, &|a, b| graph.apart(a, b));
        // The operators above, the outermost first, each over the next.
        let first = Ref::new(families::FIRST);
        let depth = above.len();
        let levels: Vec<Node> = (0..depth)
            .map(|i| {
                let (next, flip) = match i + 1 {
                    n if n == depth => (first, false),
                    n => (families::level(n), above[depth - 1 - n].1),
                };
                above[depth - 1 - i].0.map(|r| match r.index() {
                    HOLE => next.flip(flip != r.negated()),
                    _ => r,
                })
            })
            .collect();
        let root = match above.last() {
            None => first,
            Some(&(_, flip)) => families::level(0).flip(flip),
        };
        let node = |levels: &[Node], r: Ref| match r.index() {
            families::FIRST | families::SECOND => None,
            i if i >= families::level(0).index() => {
                levels.get(i - families::level(0).index()).copied()
            }
            i => Some(graph.dag.nodes()[i]),
        };
        // What the context asks of the edit itself. A stronger formula
        // implies whatever a weaker one does.
        let mut hole: Vec<Need> = Vec::new();
        let mut always = false;
        for &r in known {
            let ways = (contexts.entry((at, r)))
                .or_insert_with(|| ways(semantics, &|r| node(&levels, r), r, root, &mut below));
            for way in &ways.0 {
                match way[..] {
                    [] => always = true,
                    [(by, part)]
                        if hole.len() < HOLES
                            && !(hole.iter()).any(|&(old, p)| p == part && below(by, old)) =>
                    {
                        hole.retain(|&(old, p)| p != part || !below(old, by));
                        hole.push((by, part));
                    }
                    _ => {}
                }
            }
        }
        let mut out = Families::default();
        let nothing = [Vec::new()];
        for kind in 0..KINDS {
            if always {
                out.push(nothing.iter());
                continue;
            }
            let (op, sign) = (OPS[kind / 2], kind % 2 == 1);
            let Some(op) = op else {
                let ways: Vec<Vec<Need>> = (hole.iter())
                    .map(|&(by, part)| vec![(by, part.flip(sign))])
                    .collect();
                out.push(ways.iter());
                continue;
            };
            let (top, flip) = means(op, first, Ref::new(families::SECOND));
            for &(by, part) in &hole {
                let edit = families::level(0).flip((flip != sign) != part.negated());
                (edges.entry((by, kind, part.negated())))
                    .or_insert_with(|| ways(semantics, &|r| node(&[top], r), by, edit, &mut below));
            }
            let ways = hole
                .iter()
                .map(|&(by, part)| &edges[&(by, kind, part.negated())]);
            out.push(ways.flat_map(|ways| &ways.0));
        }
        out
    }

    /// `op` over operands, not stored.
    fn raw(&mut self, op: Op, a: Elem, b: Elem) -> Elem {
        let (node, flip) = means(op, a.means, b.means);
        let r = self.graph.node(node);
        Elem {
            tree: self.tree(op, a.tree, b.tree),
            means: self.graph.class[r.index()].unwrap_or(r).flip(flip),
        }
    }

    /// Per subtree, the subtrees above it and the operand it is in, from the
    /// innermost out.
    fn paths(&self) -> Vec<Vec<(usize, usize)>> {
        let mut paths = vec![Vec::new(); self.subs.len()];
        for at in (1..self.subs.len()).rev() {
            for (side, &kid) in self.subs[at].kids.iter().enumerate() {
                let mut path = vec![(at, side)];
                path.extend_from_slice(&paths[at]);
                paths[kid] = path;
            }
        }
        paths
    }
}

fn size(sizes: &[u32], tree: Ref) -> u32 {
    sizes[tree.index()] + u32::from(tree.negated())
}

/// `a` with each of `with` under each of `ops`, in this order, and in the
/// other too when `turn`, unless the operator commutes.
fn pairs(a: Elem, with: &[Elem], sign: bool, ops: &[BinaryOp], turn: bool, row: &mut Vec<Make>) {
    row.clear();
    for &op in ops {
        let make = |a, b| Make {
            op: Some(Op::Binary(op)),
            a,
            b,
            sign,
        };
        row.extend(with.iter().map(|&b| make(a, b)));
        if turn && !commutes(op) {
            row.extend(with.iter().map(|&b| make(b, a)));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::super::ball::Ball;
    use super::*;
    use crate::oracle::process::Limits;
    use crate::oracle::Semantics;
    use crate::search::Rng;

    fn random(rng: &mut Rng, size: usize) -> Formula {
        let formula = match size {
            0 if rng.below(8) == 0 => Formula::tt(),
            0 | 1 => Formula::atom(["a", "b", "c"][rng.below(3)]),
            2 => Formula::unary(UNARY[rng.below(3)], random(rng, 1)),
            _ => {
                let left = 1 + rng.below(size - 2);
                let (l, r) = (random(rng, left), random(rng, size - 1 - left));
                Formula::binary(BINARY[rng.below(7)], l, r)
            }
        };
        match rng.below(4) {
            0 => Formula::unary(UnaryOp::Not, formula),
            _ => formula,
        }
    }

    /// The edits of `phi`, with random sample words.
    fn around(phi: &Formula, names: &[Arc<str>], semantics: Semantics, rng: &mut Rng) -> Edits {
        let limits = Limits {
            timeout: Duration::from_secs(5),
            memory_bytes: 1 << 30,
        };
        let implies = Implies::new(names, semantics, Vec::new(), limits);
        let mut word = || (0..64).fold(0, |w, p| w | (rng.below(2) as u64) << p);
        let bank = (0..16)
            .map(|i| {
                let start = match semantics {
                    Semantics::Infinite => i % 8,
                    Semantics::Finite => 8,
                };
                (
                    Shape::Lanes { start },
                    names.iter().map(|_| word()).collect(),
                )
            })
            .collect();
        Edits::new(phi, names, implies, bank).unwrap()
    }

    /// A formula left out of a listing is one that a known formula implies,
    /// and batches list what one pass does.
    #[test]
    fn only_what_is_implied_is_left_out() {
        let names: Vec<Arc<str>> = ["a", "b", "c"].map(Arc::from).to_vec();
        let mut rng = Rng::new(5);
        let (mut left_out, mut listed) = (0, 0);
        for round in 0..40 {
            let semantics = [Semantics::Infinite, Semantics::Finite][round % 2];
            let phi = random(&mut rng, 3 + round % 7);
            let mut edits = around(&phi, &names, semantics, &mut rng);
            let list = |edits: &mut Edits, room, known: &[Ref]| -> HashSet<Ref> {
                let (mut cursor, mut all) = (Cursor::default(), HashSet::new());
                while !cursor.whole {
                    let found = edits.holding(&mut cursor, room, known, || false);
                    all.extend(found.iter().map(|e| e.means));
                }
                all
            };
            let mut near: Vec<Ref> = list(&mut edits, usize::MAX, &[]).into_iter().collect();
            near.sort_unstable();
            let known: Vec<Ref> = (0..4).map(|_| near[rng.below(near.len())]).collect();
            assert!(edits.store(usize::MAX, || false));
            let all = list(&mut edits, usize::MAX, &[]);
            assert_eq!(all, list(&mut edits, 100, &[]));
            let rest = list(&mut edits, 100, &known);
            assert!(rest.is_subset(&all));
            for &r in all.difference(&rest) {
                let by = (known.iter()).any(|&k| edits.word(&[k, r.flip(true)]) == Some(None));
                let text = edits.dag().formula(r, &names);
                assert!(by, "{phi}: {text} is left out");
                left_out += 1;
            }
            listed += rest.len();
        }
        assert!(left_out > 2000, "{left_out} of {listed}");
    }

    /// Every formula that the ball lists at a cost is here at that cost with
    /// its meaning, and nothing is here sooner than in the ball.
    #[test]
    fn the_costs_are_those_of_the_ball() {
        let names: Vec<Arc<str>> = ["a", "b", "c"].map(Arc::from).to_vec();
        let mut rng = Rng::new(21);
        // φ with a constant, where an atom can take its place.
        let constant = ["true", "X true", "!X true", "a U true"];
        for round in 0..64 {
            let size = [2, 3, 4, 5, 6, 8][round % 6];
            let (phi, most) = match constant.get(round) {
                Some(text) => (text.parse().unwrap(), 5),
                None if size < 5 => (random(&mut rng, size), 3),
                None => (random(&mut rng, size), 2),
            };
            let names = &names[..if most == 5 { 1 } else { 3 }];
            let mut ball = Ball::new(&phi, names).unwrap();
            let mut edits = around(&phi, names, Semantics::Infinite, &mut rng);
            let mut near: HashSet<Ref> = [edits.phi().means].into();
            let mut listed = near.clone();
            for cost in 1..=most {
                assert!(ball.grow(usize::MAX, || false));
                let mut cursor = Cursor::default();
                let found = edits.holding(&mut cursor, usize::MAX, &[], || false);
                assert!(cursor.whole);
                assert!(edits.store(usize::MAX, || false));
                let last = edits.subs.len() - 1;
                let class = |edits: &mut Edits, f: &Formula| -> Ref {
                    fn go(edits: &mut Edits, f: &Formula) -> Ref {
                        let none = Ref::new(0);
                        match f.node() {
                            Ltl::True => edits.stored_class(Op::True, none, none),
                            Ltl::False => edits.stored_class(Op::True, none, none).flip(true),
                            Ltl::Atom(n) => {
                                let i = edits.names.iter().position(|m| m == n).unwrap();
                                edits.stored_class(Op::Atom(i as u8), none, none)
                            }
                            Ltl::Unary(UnaryOp::Not, a) => go(edits, a).flip(true),
                            Ltl::Unary(op, a) => {
                                let a = go(edits, a);
                                edits.stored_class(Op::Unary(*op), a, a)
                            }
                            Ltl::Binary(op, a, b) => {
                                let (a, b) = (go(edits, a), go(edits, b));
                                edits.stored_class(Op::Binary(*op), a, b)
                            }
                        }
                    }
                    go(edits, f)
                };
                let want: HashSet<Ref> = (ball.level(cost).iter())
                    .map(|&t| class(&mut edits, &ball.formula(t)))
                    .collect();
                near.extend(&want);
                let stored: Vec<Ref> = edits.subs[last].all[cost].iter().map(|e| e.means).collect();
                let texts: Vec<Formula> = found.iter().map(|e| edits.formula(e.tree)).collect();
                let streamed: HashSet<Ref> = texts.iter().map(|f| class(&mut edits, f)).collect();
                for &r in stored.iter().chain(&streamed) {
                    let text = edits.dag().formula(r, names);
                    assert!(near.contains(&r), "{phi}: {text} is not of cost {cost}");
                }
                let earlier = listed.clone();
                listed.extend(stored);
                for r in &want {
                    let text = edits.dag().formula(*r, names);
                    assert!(
                        listed.contains(r),
                        "{phi}: {text} of cost {cost} is missing"
                    );
                    assert!(
                        streamed.contains(r) || earlier.contains(r),
                        "{phi}: {text} is neither streamed nor cheaper"
                    );
                }
                // What is new at this cost is streamed as well.
                for e in &edits.subs[last].all[cost] {
                    let text = edits.formula(e.tree);
                    assert!(streamed.contains(&e.means), "{phi}: {text} is not streamed");
                }
            }
        }
    }
}
