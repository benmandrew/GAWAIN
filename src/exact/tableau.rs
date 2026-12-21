//! Satisfiability of small formulas, decided in process.
//!
//! The catalogue asks millions of equivalence questions about formulas of a
//! few nodes, which is far too many for one Spot exec each. This is the
//! usual LTL tableau, with one *promise* bit per temporal node: what the
//! node (or, for `X a`, its operand) is worth at the next position. A
//! position is then one assignment to the atoms and the promises, and every
//! node's value follows from it, so all positions are evaluated together as
//! bit-sliced truth tables. A *hub* is a vector of promised values. A
//! position is an edge from the hub it keeps to the hub it promises, and a
//! word is a path. An infinite word also needs each `U` and `F` that holds
//! to be fulfilled, and each `W` that fails to be refuted, infinitely often
//! or not be pending, which is one fairness mark per such node. A finite
//! word ends at a position whose promises are the values an empty future
//! gives.
//!
//! The cost is 2^(atoms + temporal nodes), so a question over
//! [`MAX_BITS`] is refused and the caller asks Spot.

use super::dag::{Dag, Node, Ref};
use super::words::Word;
use crate::oracle::Semantics;

/// The most atoms and temporal nodes, together, that a question may have,
/// unless [`Tableau::with_max_bits`] sets another limit.
pub const MAX_BITS: usize = 20;

/// What to look for.
#[derive(Clone, Copy, Debug)]
pub enum Goal<'a> {
    /// A word on which every formula holds.
    All(&'a [Ref]),
    /// A word on which exactly one of the two holds.
    Differ(Ref, Ref),
}

/// The answer to one question.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// No word meets the goal.
    Never,
    /// This word meets it.
    Word(Word),
    /// The question is over the limit.
    TooLarge,
}

/// The decision procedure, with its buffers kept between questions.
#[derive(Debug)]
pub struct Tableau {
    max_bits: usize,
    /// Per node of the graph: the question it was last seen in, and its slot.
    seen: Vec<(u32, u32)>,
    question: u32,
    order: Vec<u32>,
    values: Vec<u64>,
    keeps: Vec<u32>,
    marks: Vec<u32>,
    first: Vec<u32>,
    edges: Vec<u32>,
}

const MASKS: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

impl Default for Tableau {
    fn default() -> Self {
        Tableau::with_max_bits(MAX_BITS)
    }
}

impl Tableau {
    /// A procedure that refuses questions over `max_bits`, for a caller with
    /// a faster way to settle those.
    pub fn with_max_bits(max_bits: usize) -> Self {
        Tableau {
            max_bits,
            seen: Vec::new(),
            question: 0,
            order: Vec::new(),
            values: Vec::new(),
            keeps: Vec::new(),
            marks: Vec::new(),
            first: Vec::new(),
            edges: Vec::new(),
        }
    }

    /// Looks for a word over `n_atoms` atoms that meets `goal`.
    pub fn solve(
        &mut self,
        dag: &Dag,
        goal: Goal<'_>,
        semantics: Semantics,
        n_atoms: usize,
    ) -> Answer {
        let pair;
        let roots = match goal {
            Goal::All(roots) => roots,
            Goal::Differ(a, b) => {
                pair = [a, b];
                &pair
            }
        };
        self.collect(dag, roots);
        let nodes = dag.nodes();
        let mut atoms: Vec<u8> = Vec::new();
        let mut temporal: Vec<u32> = Vec::new();
        for &i in &self.order {
            match nodes[i as usize] {
                Node::Atom(a) if !atoms.contains(&a) => atoms.push(a),
                Node::Next(_) | Node::Eventually(_) | Node::Until(..) | Node::WeakUntil(..) => {
                    temporal.push(i)
                }
                _ => {}
            }
        }
        let (na, nt) = (atoms.len(), temporal.len());
        let bits = na + nt;
        if bits > self.max_bits {
            return Answer::TooLarge;
        }
        let positions = 1usize << bits;
        let stride = positions.div_ceil(64);
        let live = if bits < 6 {
            (1u64 << positions) - 1
        } else {
            u64::MAX
        };
        self.evaluate(nodes, &atoms, stride);
        // Positions that meet the goal as the first of the word.
        let value = |me: &Self, r: Ref, w: usize| -> u64 {
            let slot = me.seen[r.index()].1 as usize;
            me.values[slot * stride + w] ^ r.sign()
        };
        let starts: Vec<u64> = (0..stride)
            .map(|w| {
                live & match goal {
                    Goal::All(roots) => roots.iter().fold(u64::MAX, |m, &r| m & value(self, r, w)),
                    Goal::Differ(a, b) => value(self, a, w) ^ value(self, b, w),
                }
            })
            .collect();
        if starts.iter().all(|&w| w == 0) {
            return Answer::Never;
        }
        self.keeps.clear();
        self.keeps.resize(positions, 0);
        self.marks.clear();
        self.marks.resize(positions, 0);
        let mut end = 0u32;
        let mut n_marks = 0;
        for (j, &i) in temporal.iter().enumerate() {
            let me = Ref::new(i as usize);
            let (kept, last) = match nodes[i as usize] {
                Node::Next(a) => (a, true),
                Node::WeakUntil(..) => (me, true),
                _ => (me, false),
            };
            end |= u32::from(last) << j;
            let mark = !matches!(nodes[i as usize], Node::Next(_));
            for w in 0..stride {
                let mut keep = value(self, kept, w) & live;
                while keep != 0 {
                    self.keeps[w * 64 + keep.trailing_zeros() as usize] |= 1 << j;
                    keep &= keep - 1;
                }
                let mut fair = live
                    & match nodes[i as usize] {
                        Node::Eventually(a) => !value(self, me, w) | value(self, a, w),
                        Node::Until(_, b) => !value(self, me, w) | value(self, b, w),
                        Node::WeakUntil(a, b) => {
                            value(self, me, w) | !(value(self, a, w) | value(self, b, w))
                        }
                        _ => 0,
                    };
                while fair != 0 {
                    self.marks[w * 64 + fair.trailing_zeros() as usize] |= 1 << n_marks;
                    fair &= fair - 1;
                }
            }
            n_marks += u32::from(mark);
        }
        // Edges grouped by the hub they keep.
        let hubs = 1usize << nt;
        self.first.clear();
        self.first.resize(hubs + 1, 0);
        for &h in &self.keeps {
            self.first[h as usize + 1] += 1;
        }
        for h in 0..hubs {
            self.first[h + 1] += self.first[h];
        }
        self.edges.clear();
        self.edges.resize(positions, 0);
        let mut next = self.first.clone();
        for (p, &h) in self.keeps.iter().enumerate() {
            self.edges[next[h as usize] as usize] = p as u32;
            next[h as usize] += 1;
        }
        let starts: Vec<u32> = (starts.iter().enumerate())
            .flat_map(|(w, &bits)| {
                (0..64)
                    .filter(move |b| bits >> b & 1 == 1)
                    .map(move |b| (w * 64 + b) as u32)
            })
            .collect();
        let path = match semantics {
            Semantics::Finite => self.finite(&starts, na, hubs, end),
            Semantics::Infinite => self.infinite(&starts, na, hubs, (1u32 << n_marks) - 1),
        };
        let Some((path, start)) = path else {
            return Answer::Never;
        };
        let mut letters = vec![vec![false; n_atoms]; path.len()];
        for (letter, p) in letters.iter_mut().zip(&path) {
            for (j, &a) in atoms.iter().enumerate() {
                letter[a as usize] = p >> j & 1 == 1;
            }
        }
        Answer::Word(Word::new(&letters, start))
    }

    /// Lists the nodes under `roots`, children first, and gives each a slot.
    fn collect(&mut self, dag: &Dag, roots: &[Ref]) {
        self.question = self.question.wrapping_add(1);
        if self.question == 0 {
            self.seen.clear();
            self.question = 1;
        }
        if self.seen.len() < dag.nodes().len() {
            self.seen.resize(dag.nodes().len(), (0, 0));
        }
        self.order.clear();
        let mut stack: Vec<u32> = roots.iter().map(|r| r.index() as u32).collect();
        while let Some(i) = stack.pop() {
            let seen = &mut self.seen[i as usize];
            if seen.0 == self.question {
                continue;
            }
            seen.0 = self.question;
            self.order.push(i);
            match dag.nodes()[i as usize] {
                Node::True | Node::Atom(_) => {}
                Node::Next(a) | Node::Eventually(a) => stack.push(a.index() as u32),
                Node::And(a, b) | Node::Iff(a, b) | Node::Until(a, b) | Node::WeakUntil(a, b) => {
                    stack.extend([a.index() as u32, b.index() as u32])
                }
            }
        }
        // Children have smaller indices than their parents.
        self.order.sort_unstable();
        for (slot, &i) in self.order.iter().enumerate() {
            self.seen[i as usize].1 = slot as u32;
        }
    }

    /// The value of every node at every position, as truth tables.
    fn evaluate(&mut self, nodes: &[Node], atoms: &[u8], stride: usize) {
        self.values.clear();
        self.values.resize(self.order.len() * stride, 0);
        let variable = |j: usize, w: usize| -> u64 {
            match MASKS.get(j) {
                Some(&mask) => mask,
                None => ((w >> (j - 6) & 1) as u64).wrapping_neg(),
            }
        };
        let mut promise = atoms.len();
        for slot in 0..self.order.len() {
            let node = nodes[self.order[slot] as usize];
            let temporal = matches!(
                node,
                Node::Next(_) | Node::Eventually(_) | Node::Until(..) | Node::WeakUntil(..)
            );
            let (done, rest) = self.values.split_at_mut(slot * stride);
            let seen = &self.seen;
            let get = |r: Ref, w: usize| done[seen[r.index()].1 as usize * stride + w] ^ r.sign();
            for (w, out) in rest[..stride].iter_mut().enumerate() {
                *out = match node {
                    Node::True => u64::MAX,
                    Node::Atom(a) => {
                        let j = atoms.iter().position(|&b| b == a).expect("a listed atom");
                        variable(j, w)
                    }
                    Node::And(a, b) => get(a, w) & get(b, w),
                    Node::Iff(a, b) => !(get(a, w) ^ get(b, w)),
                    Node::Next(_) => variable(promise, w),
                    Node::Eventually(a) => get(a, w) | variable(promise, w),
                    Node::Until(a, b) | Node::WeakUntil(a, b) => {
                        get(b, w) | (get(a, w) & variable(promise, w))
                    }
                };
            }
            promise += usize::from(temporal);
        }
    }

    fn out(&self, hub: u32) -> &[u32] {
        let h = hub as usize;
        &self.edges[self.first[h] as usize..self.first[h + 1] as usize]
    }

    /// The shortest path of positions from a start to a position that
    /// `stop` accepts, staying in hubs that `within` accepts.
    fn path(
        &self,
        starts: &[u32],
        na: usize,
        hubs: usize,
        within: impl Fn(u32) -> bool,
        stop: impl Fn(u32) -> bool,
    ) -> Option<Vec<u32>> {
        const NONE: u32 = u32::MAX;
        let mut via = vec![NONE; hubs];
        // Each reached hub, with the position that reached it and that
        // position's own predecessor hub.
        let mut queue = std::collections::VecDeque::new();
        let mut from: Vec<(u32, u32)> = Vec::new();
        for &p in starts {
            from.push((p, NONE));
            queue.push_back(from.len() - 1);
        }
        while let Some(at) = queue.pop_front() {
            let p = from[at].0;
            if stop(p) {
                let mut path = Vec::new();
                let mut at = at as u32;
                while at != NONE {
                    path.push(from[at as usize].0);
                    at = from[at as usize].1;
                }
                path.reverse();
                return Some(path);
            }
            let hub = p >> na;
            if via[hub as usize] != NONE || !within(hub) {
                continue;
            }
            via[hub as usize] = p;
            for &q in self.out(hub) {
                from.push((q, at as u32));
                queue.push_back(from.len() - 1);
            }
        }
        None
    }

    fn finite(
        &self,
        starts: &[u32],
        na: usize,
        hubs: usize,
        end: u32,
    ) -> Option<(Vec<u32>, usize)> {
        let path = self.path(starts, na, hubs, |_| true, |p| p >> na == end)?;
        let len = path.len();
        Some((path, len))
    }

    fn infinite(
        &self,
        starts: &[u32],
        na: usize,
        hubs: usize,
        all: u32,
    ) -> Option<(Vec<u32>, usize)> {
        let component = self.fair_component(starts, na, hubs, all)?;
        let inside = |h: u32| component[h as usize];
        let mut path = self.path(starts, na, hubs, |_| true, |p| inside(p >> na))?;
        let home = path.last().expect("a start") >> na;
        let start = path.len();
        let mut left = all;
        let mut hub = home;
        // Collect the marks, then return. At least one step, so the loop is
        // not empty.
        while left != 0 || path.len() == start || hub != home {
            let wanted = |p: u32| {
                inside(p >> na)
                    && if left != 0 {
                        self.marks[p as usize] & left != 0
                    } else {
                        p >> na == home
                    }
            };
            let step = self
                .path(self.out(hub), na, hubs, inside, wanted)
                .expect("a strongly connected component");
            for &p in &step {
                left &= !self.marks[p as usize];
            }
            path.extend(&step);
            hub = path.last().expect("a step") >> na;
        }
        Some((path, start))
    }

    /// The hubs of a strongly connected component, reachable from `starts`,
    /// whose inner edges carry every mark of `all`.
    fn fair_component(
        &self,
        starts: &[u32],
        na: usize,
        hubs: usize,
        all: u32,
    ) -> Option<Vec<bool>> {
        // Tarjan, iterative. `low` is 0 for an unvisited hub.
        let mut index = vec![0u32; hubs];
        let mut low = vec![0u32; hubs];
        let mut done = vec![false; hubs];
        let mut stack: Vec<u32> = Vec::new();
        let mut calls: Vec<(u32, usize)> = Vec::new();
        let mut count = 0;
        for &p in starts {
            let root = p >> na;
            if index[root as usize] != 0 {
                continue;
            }
            calls.push((root, 0));
            while let Some(&mut (h, ref mut edge)) = calls.last_mut() {
                let v = h as usize;
                if *edge == 0 {
                    count += 1;
                    index[v] = count;
                    low[v] = count;
                    stack.push(h);
                }
                if let Some(&p) = self.out(h).get(*edge) {
                    *edge += 1;
                    let to = p >> na;
                    let u = to as usize;
                    if index[u] == 0 {
                        calls.push((to, 0));
                    } else if !done[u] {
                        low[v] = low[v].min(index[u]);
                    }
                    continue;
                }
                let dead_end = self.out(h).is_empty();
                calls.pop();
                if let Some(&(parent, _)) = calls.last() {
                    low[parent as usize] = low[parent as usize].min(low[v]);
                }
                if low[v] == index[v] {
                    let at = stack.iter().rposition(|&s| s == h).expect("on the stack");
                    let members = stack.split_off(at);
                    let mut inner = false;
                    let mut marks = 0;
                    if !dead_end {
                        let mut inside = vec![false; hubs];
                        for &m in &members {
                            inside[m as usize] = true;
                        }
                        for &m in &members {
                            for &p in self.out(m) {
                                if inside[(p >> na) as usize] {
                                    inner = true;
                                    marks |= self.marks[p as usize];
                                }
                            }
                        }
                        if inner && marks == all {
                            return Some(inside);
                        }
                    }
                    for &m in &members {
                        done[m as usize] = true;
                    }
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::ltl::Formula;

    fn ask(a: &str, b: &str, semantics: Semantics) -> Answer {
        let atoms: Vec<Arc<str>> = ["a", "b", "c"].map(Arc::from).to_vec();
        let mut dag = Dag::default();
        let mut add = |t: &str| dag.add(&t.parse::<Formula>().unwrap(), &atoms).unwrap();
        let (a, b) = (add(a), add(b));
        Tableau::default().solve(&dag, Goal::Differ(a, b), semantics, 3)
    }

    #[test]
    fn decides_known_laws() {
        use Semantics::{Finite, Infinite};
        for (a, b, infinite, finite) in [
            ("F (a | b)", "F a | F b", true, true),
            ("G F a", "F G a", false, true),
            ("a W b", "(a U b) | G a", true, true),
            ("a W b", "a U b", false, false),
            ("X !a", "!X a", true, false),
            ("X false", "false", true, false),
            ("a R b", "b W (a & b)", true, true),
            ("F G a & F G b", "F G (a & b)", true, true),
            ("G F a & G F b", "G F (a & b)", false, true),
            ("a U (b U c)", "(a U b) U c", false, false),
            ("F X a", "X F a", true, false),
        ] {
            for (semantics, same) in [(Infinite, infinite), (Finite, finite)] {
                let answer = ask(a, b, semantics);
                assert_eq!(answer == Answer::Never, same, "{a} == {b} ({semantics:?})");
            }
        }
    }
}
