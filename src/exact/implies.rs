//! Whether one formula implies another, the cheapest way first.
//!
//! The candidates for a repair are edits of one formula, so two of them
//! share most of it and differ at a place or two. [`Implies::below`] uses
//! that: an operator is monotone in each operand, up to a sign, so the
//! question splits into ones about the operands, and a subformula that both
//! sides have can be read as an atom. Both only ever prove an implication.
//! What they leave open goes to the tableau in full, and to Spot when it is
//! too large for that.

use std::collections::HashMap;
use std::sync::Arc;

use super::dag::{Dag, Node, Ref};
use super::tableau::{Answer, Goal, Tableau};
use super::words::Word;
use crate::ltl::Formula;
use crate::oracle::process::Limits;
use crate::oracle::{implications_with_witnesses, Semantics};

/// Atoms and temporal nodes over which Spot decides a question.
const FULL_BITS: usize = 14;

/// Atoms and temporal nodes of a question with its shared parts read as
/// atoms, over which it is left open. These are asked by the million.
const OUTLINE_BITS: usize = 10;

/// Those left of a question that has more than `OUTLINE_BITS`.
const CUT_BITS: usize = 7;

/// The decision procedures, and what they have proved.
#[derive(Debug)]
pub struct Implies {
    names: Vec<Arc<str>>,
    semantics: Semantics,
    /// Sets of atoms of which at most one holds in a letter.
    groups: Vec<Vec<u8>>,
    limits: Limits,
    full: Tableau,
    outline: Tableau,
    marks: Marks,
    /// Answers of `below`, for one graph.
    known: HashMap<(Ref, Ref), bool>,
}

impl Implies {
    /// Implication over words of `semantics` on which at most one atom of
    /// each of `groups` holds at a time. `limits` bound each Spot exec.
    pub fn new(
        names: &[Arc<str>],
        semantics: Semantics,
        groups: Vec<Vec<u8>>,
        limits: Limits,
    ) -> Self {
        Implies {
            names: names.to_vec(),
            semantics,
            groups,
            limits,
            full: Tableau::with_max_bits(FULL_BITS),
            outline: Tableau::with_max_bits(OUTLINE_BITS),
            marks: Marks::default(),
            known: HashMap::new(),
        }
    }

    /// The semantics of the words.
    pub(super) fn semantics(&self) -> Semantics {
        self.semantics
    }

    /// Whether `a` is proved to imply `b` in `dag`, on all words, by
    /// splitting the question. `apart` may say that a word tells two
    /// formulas apart, the first true and the second false at some position.
    /// Every call is about the same growing graph, which has equal nodes once.
    pub fn below(&mut self, dag: &Dag, a: Ref, b: Ref, apart: &impl Fn(Ref, Ref) -> bool) -> bool {
        if a == b {
            return true;
        }
        if let Some(&known) = self.known.get(&(a, b)) {
            return known;
        }
        let holds = !apart(a, b)
            && (self.split(dag, a, b, apart)
                || self.split(dag, b.flip(true), a.flip(true), apart)
                || self.in_outline(dag, Goal::All(&[a, b.flip(true)])));
        self.known.insert((a, b), holds);
        holds
    }

    /// `below` by the operators at the root of `a` and of `b`.
    fn split(&mut self, dag: &Dag, a: Ref, b: Ref, apart: &impl Fn(Ref, Ref) -> bool) -> bool {
        let semantics = self.semantics;
        let node = |r: Ref| Some(dag.nodes()[r.index()]);
        split(semantics, &node, a, b, &mut |a, b| {
            self.below(dag, a, b, apart)
        })
    }

    /// `below`, or the question with its shared parts read as atoms when it
    /// is larger than `below` takes.
    pub fn proved(&mut self, dag: &Dag, a: Ref, b: Ref) -> bool {
        let (small, goal, n) = self
            .marks
            .outline(dag, a, b.flip(true), FULL_BITS, FULL_BITS);
        self.full.solve(&small, Goal::All(&goal), self.semantics, n) == Answer::Never
    }

    /// Whether `a` and `b` are proved to mean the same.
    pub fn same(&mut self, dag: &Dag, a: Ref, b: Ref) -> bool {
        a == b || self.in_outline(dag, Goal::Differ(a, b)) || {
            let n = self.names.len();
            (self.outline).solve(dag, Goal::Differ(a, b), self.semantics, n) == Answer::Never
        }
    }

    /// Whether no word meets `goal`, whatever the subformulas that its two
    /// sides share mean.
    fn in_outline(&mut self, dag: &Dag, goal: Goal<'_>) -> bool {
        let (a, b) = match goal {
            Goal::All(&[a, b]) | Goal::Differ(a, b) => (a, b),
            Goal::All(_) => return false,
        };
        let (small, [a, b], n) = self.marks.outline(dag, a, b, OUTLINE_BITS, CUT_BITS);
        let goal = match goal {
            Goal::All(_) => Goal::All(&[a, b]),
            Goal::Differ(..) => Goal::Differ(a, b),
        };
        self.outline.solve(&small, goal, self.semantics, n) == Answer::Never
    }

    /// A word that keeps the groups exclusive and on which all of `goal`
    /// holds, `Some(None)` when there is none, or `None` when undecided.
    /// Atoms outside `goal` are false throughout, so that the word keeps
    /// the groups on every atom and is a witness for other questions too.
    pub fn word(&mut self, from: &Dag, goal: &[Ref]) -> Option<Option<Word>> {
        let mut dag = Dag::default();
        let mut goal: Vec<Ref> = (goal.iter())
            .map(|r| {
                let node = from.nodes()[r.index()];
                from.excerpt(node, &mut dag, &mut Vec::new())
                    .flip(r.negated())
            })
            .collect();
        goal.extend(self.exclusive(&mut dag));
        let present: Vec<usize> = (dag.nodes().iter())
            .filter_map(|node| match *node {
                Node::Atom(a) => Some(a as usize),
                _ => None,
            })
            .collect();
        let n = self.names.len();
        match self.full.solve(&dag, Goal::All(&goal), self.semantics, n) {
            Answer::Never => return Some(None),
            Answer::Word(word) => return Some(Some(word.only(&present))),
            Answer::TooLarge => {}
        }
        let all = (goal.into_iter()).reduce(|l, g| dag.push(Node::And(l, g)))?;
        let (all, never) = (dag.formula(all, &self.names), Formula::ff());
        let pair = [(&all, &never)];
        let asked =
            implications_with_witnesses(&pair, self.semantics, &self.names, &mut 1, self.limits);
        match asked {
            Ok((holds, _)) if holds[0] => Some(None),
            Ok((_, words)) => (words.first()).map(|w| Some(Word::from_packed(w).only(&present))),
            Err(_) => None,
        }
    }

    /// For the atoms in `dag`, that at most one of each group ever holds.
    fn exclusive(&self, dag: &mut Dag) -> Vec<Ref> {
        let mut clash: Option<Ref> = None;
        for group in &self.groups {
            let atoms: Vec<Ref> = (0..dag.nodes().len())
                .filter(|&i| matches!(dag.nodes()[i], Node::Atom(a) if group.contains(&a)))
                .map(Ref::new)
                .collect();
            for (i, &a) in atoms.iter().enumerate() {
                for &b in &atoms[..i] {
                    let both = dag.share(Node::And(b, a));
                    clash = Some(match clash {
                        Some(c) => dag
                            .share(Node::And(c.flip(true), both.flip(true)))
                            .flip(true),
                        None => both,
                    });
                }
            }
        }
        clash
            .map(|c| dag.share(Node::Eventually(c)).flip(true))
            .into_iter()
            .collect()
    }
}

/// What a question that splits is answered with.
pub(super) trait Answered: Sized {
    /// The answer to a question that is proved, or that is left open.
    fn settled(holds: bool) -> Self;
    /// This and `other`.
    fn and(self, other: impl FnOnce() -> Self) -> Self;
    /// This or `other`.
    fn or(self, other: impl FnOnce() -> Self) -> Self;
}

impl Answered for bool {
    fn settled(holds: bool) -> Self {
        holds
    }
    fn and(self, other: impl FnOnce() -> Self) -> Self {
        self && other()
    }
    fn or(self, other: impl FnOnce() -> Self) -> Self {
        self || other()
    }
}

/// Whether `a` implies `b`, by the operators at their roots and the answers
/// `le` about their operands. `node` gives the operator of a formula, or
/// none when it is not known.
pub(super) fn split<A: Answered>(
    semantics: Semantics,
    node: &impl Fn(Ref) -> Option<Node>,
    a: Ref,
    b: Ref,
    le: &mut impl FnMut(Ref, Ref) -> A,
) -> A {
    let not = |r: Ref| r.flip(true);
    let (Some(na), Some(nb)) = (node(a), node(b)) else {
        return A::settled(false);
    };
    let (pa, pb) = ((na, a.negated()), (nb, b.negated()));
    match (pa, pb) {
        ((Node::True, true), _) | (_, (Node::True, false)) => return A::settled(true),
        (_, (Node::And(x, y), false)) => return le(a, x).and(|| le(a, y)),
        _ => {}
    }
    let back = || lasts_back(semantics, node, b);
    let by_operand = match pa {
        (Node::And(x, y), false) => le(x, b).or(|| le(y, b)),
        // `G !x` implies `!x`.
        (Node::Eventually(x), true) => le(not(x), b),
        (Node::Until(x, y) | Node::WeakUntil(x, y), false) => {
            le(y, b).and(|| match matches!(na, Node::Until(..)) && back() {
                true => A::settled(true),
                false => le(x, b),
            })
        }
        // What holds later holds now.
        (Node::Eventually(x), false) if back() => le(x, b),
        (Node::Next(x), false) if semantics == Semantics::Infinite && back() => le(x, b),
        (Node::Next(x), true) if back() => le(not(x), b),
        _ => A::settled(false),
    };
    by_operand.or(|| match (pa, pb) {
        ((Node::Eventually(x), false), (Node::Eventually(y), false)) => le(x, y),
        ((Node::Next(x), false), (Node::Next(y), false)) => le(x, y),
        ((Node::Next(x), true), (Node::Next(y), false)) => le(not(x), y),
        ((Node::Until(_, x), false), (Node::Eventually(y), false)) => le(x, y),
        ((Node::Until(x, y), false), (Node::Until(v, w) | Node::WeakUntil(v, w), false))
        | ((Node::WeakUntil(x, y), false), (Node::WeakUntil(v, w), false)) => {
            le(y, w).and(|| le(x, v))
        }
        ((Node::Eventually(x), true), (Node::WeakUntil(v, _), false)) => le(not(x), v),
        _ => A::settled(false),
    })
}

/// Whether `r` is seen to hold now when it holds at any later position, so
/// that `F r` is `r`.
fn lasts_back(semantics: Semantics, node: &impl Fn(Ref) -> Option<Node>, r: Ref) -> bool {
    let go = |c: Ref| lasts_back(semantics, node, c);
    match node(r) {
        Some(Node::True) => true,
        Some(Node::And(a, b)) => go(a.flip(r.negated())) && go(b.flip(r.negated())),
        Some(Node::Eventually(a)) => !r.negated() || go(a.flip(true)),
        // At the end of a finite word `X a` holds whatever held before.
        Some(Node::Next(a)) if r.negated() || semantics == Semantics::Infinite => {
            go(a.flip(r.negated()))
        }
        _ => false,
    }
}

const FIRST: u64 = 1;
const SECOND: u64 = 2;
const BOTH: u64 = 3;

/// Per node of the graph, the question that last met it, and how.
#[derive(Debug, Default)]
struct Marks {
    question: u64,
    /// Four times the question, and which side has the node: `FIRST`,
    /// `SECOND`, or `BOTH`.
    met: Vec<u64>,
    /// The node's copy in the question, once made.
    copy: Vec<(u64, Ref)>,
    next: Vec<usize>,
    /// The number of the pass of `open` that last met the node.
    cut: Vec<u64>,
    opened: u64,
}

impl Marks {
    /// `a` and `b` with an atom for each subformula that both have and for
    /// the deepest others, so that at most `most` atoms and temporal nodes
    /// are left, or `cut` when there are more. Also the number of atoms.
    fn outline(
        &mut self,
        dag: &Dag,
        a: Ref,
        b: Ref,
        most: usize,
        cut: usize,
    ) -> (Dag, [Ref; 2], usize) {
        self.question += 1;
        self.met.resize(dag.nodes().len(), 0);
        (self.copy).resize(dag.nodes().len(), (0, Ref::new(0)));
        let mine = 4 * self.question;
        self.visit(dag, a, |met| {
            let new = *met != mine + FIRST;
            *met = mine + FIRST;
            new
        });
        self.visit(dag, b, |met| {
            let shared = *met == mine + FIRST || *met == mine + BOTH;
            let new = !shared && *met != mine + SECOND;
            *met = mine + if shared { BOTH } else { SECOND };
            // What is under a shared node stays out of the question.
            new
        });
        if !self.open(dag, [a, b], mine + BOTH, most) {
            self.open(dag, [a, b], mine + BOTH, cut);
        }
        let (mut out, mut n) = (Dag::default(), 0);
        let pair = [a, b].map(|r| self.add(dag, r, &mut out, &mut n));
        (out, pair, n.min(255))
    }

    /// Marks as `shared` every node that does not fit into `most` atoms and
    /// temporal nodes when the nodes closest to `roots` go first. Says
    /// whether all of them fit.
    fn open(&mut self, dag: &Dag, roots: [Ref; 2], shared: u64, most: usize) -> bool {
        self.opened += 1;
        let opened = self.opened;
        let mut all = true;
        self.cut.resize(dag.nodes().len(), 0);
        // Those met, of which the ones from `at` on count as atoms.
        let mut met: Vec<usize> = Vec::new();
        for r in roots {
            if self.cut[r.index()] != opened {
                self.cut[r.index()] = opened;
                met.push(r.index());
            }
        }
        let (mut bits, mut at) = (met.len(), 0);
        while let Some(&i) = met.get(at) {
            at += 1;
            let node = dag.nodes()[i];
            let temporal = match node {
                Node::True => {
                    bits -= 1;
                    continue;
                }
                Node::Atom(_) => continue,
                _ if self.met[i] == shared => continue,
                Node::And(..) | Node::Iff(..) => 0,
                _ => 1,
            };
            let mut new: [Option<usize>; 2] = [None; 2];
            node.map(|c| {
                if self.cut[c.index()] != opened && new[0] != Some(c.index()) {
                    new[usize::from(new[0].is_some())] = Some(c.index());
                }
                c
            });
            let with = bits - 1 + temporal + new.iter().flatten().count();
            if with > most {
                self.met[i] = shared;
                all = false;
                continue;
            }
            bits = with;
            for i in new.into_iter().flatten() {
                self.cut[i] = opened;
                met.push(i);
            }
        }
        all
    }

    /// Goes down from `r` while `enter` says so.
    fn visit(&mut self, dag: &Dag, r: Ref, enter: impl Fn(&mut u64) -> bool) {
        self.next.push(r.index());
        while let Some(i) = self.next.pop() {
            if enter(&mut self.met[i]) {
                dag.nodes()[i].map(|c| {
                    self.next.push(c.index());
                    c
                });
            }
        }
    }

    fn add(&mut self, dag: &Dag, r: Ref, out: &mut Dag, n: &mut usize) -> Ref {
        let i = r.index();
        if self.copy[i].0 != self.question {
            let copy = match dag.nodes()[i] {
                Node::True => out.push(Node::True),
                node if self.met[i] == 4 * self.question + BOTH
                    || matches!(node, Node::Atom(_)) =>
                {
                    *n += 1;
                    // Past 255 atoms the question is refused all the same.
                    out.push(Node::Atom((*n - 1).min(255) as u8))
                }
                node => {
                    let node = node.map(|c| self.add(dag, c, out, n));
                    out.push(node)
                }
            };
            self.copy[i] = (self.question, copy);
        }
        self.copy[i].1.flip(r.negated())
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use crate::ltl::tests::random_formulas;

    /// Adds `f` to `dag`, with equal nodes once.
    fn add(dag: &mut Dag, f: &Formula, names: &[Arc<str>]) -> Ref {
        let mut alone = Dag::default();
        let r = alone.add(f, names).unwrap();
        (alone.excerpt(alone.nodes()[r.index()], dag, &mut Vec::new())).flip(r.negated())
    }

    /// What is proved by splitting is true by the tableau in full, on
    /// infinite and finite words, and most implications are proved.
    #[test]
    fn what_splitting_proves_is_true() {
        let names: Vec<Arc<str>> = ["a", "b", "c"].map(Arc::from).to_vec();
        let limits = Limits {
            timeout: Duration::from_secs(5),
            memory_bytes: 1 << 30,
        };
        for semantics in [Semantics::Infinite, Semantics::Finite] {
            let mut implies = Implies::new(&names, semantics, Vec::new(), limits);
            let mut dag = Dag::default();
            let formulas: Vec<Ref> = (random_formulas(120, 5).iter())
                .filter(|f| f.atoms().iter().all(|a| names.contains(a)))
                .map(|f| add(&mut dag, f, &names))
                .collect();
            let (mut proved, mut open) = (0, 0);
            for &a in &formulas {
                for &b in &formulas {
                    let word = implies.word(&dag, &[a, b.flip(true)]).unwrap();
                    let below = implies.below(&dag, a, b, &|_, _| false);
                    let text = |r| dag.formula(r, &names).to_string();
                    assert!(!below || word.is_none(), "{} => {}", text(a), text(b));
                    proved += usize::from(below);
                    open += usize::from(!below && word.is_none());
                }
            }
            assert!(proved > 10 * open && proved > 200, "{proved} {open}");
        }
    }

    #[test]
    fn a_question_too_large_in_full_splits() {
        let names: Vec<Arc<str>> = (0..20).map(|i| format!("p{i}").into()).collect();
        let limits = Limits {
            timeout: Duration::from_secs(5),
            memory_bytes: 1 << 30,
        };
        let mut implies = Implies::new(&names, Semantics::Infinite, Vec::new(), limits);
        let wide = |tail: &str| {
            let parts: Vec<String> = (0..8).map(|i| format!("F p{i}")).collect();
            format!("({}) & {tail}", parts.join(" & "))
        };
        let mut dag = Dag::default();
        let mut add = |text: String| add(&mut dag, &text.parse().unwrap(), &names);
        let (strong, weak) = (add(wide("G p19")), add(wide("F p19")));
        assert!(implies.below(&dag, strong, weak, &|_, _| false));
        assert!(!implies.below(&dag, weak, strong, &|_, _| false));
    }
}
