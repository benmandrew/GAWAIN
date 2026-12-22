//! The closest repairs of φ, and the strongest of those.
//!
//! A repair is a formula that holds on the model M and that the first letter
//! of a run does not settle. [`Solver::tier`] takes the formulas of one edit
//! cost ([`Edits`]) and returns the repairs among them that no other of that
//! cost or less implies, one per equivalence class. The first cost with a
//! repair is then the least of any formula over the atoms, because every
//! cheaper one was refuted.
//!
//! Most formulas fail on a run of M that is already known, and evaluating
//! one on a packed run takes well under a microsecond. The rest are taken
//! strongest first by how many sample words they accept. One that a repair
//! implies is skipped. Otherwise M is asked, and a no comes with a run that
//! refutes others too.
//!
//! Words that a repair must reject can be given too ([`Model::negatives`]).
//! A formula that accepts one is left out as a formula that a run refutes
//! is. [`Solver::question`] picks such a word, or one to add to the runs,
//! that splits the repairs found.

use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;
use std::time::Instant;

use super::dag::{Dag, Node, Ref};
use super::edits::{Cursor, Edits, Elem};
use super::implies::Implies;
use super::words::{Shape, Word};
use crate::ltl::{Formula, Node as Ltl};
use crate::oracle::process::Limits;
use crate::oracle::{Lasso, Semantics, Valuation, Verdict};
use crate::search::Rng;

/// Machine words of eight sample words each. Half are random, and half are
/// runs of M with up to three letters changed.
const SAMPLE: usize = 64;

/// Formulas that one batch of a tier holds. Each batch is solved, and what it
/// finds discards formulas of the next ones before they are built.
const BATCH: usize = 8192;

/// How many of the formulas found discard others in this way.
const BUSY: usize = 64;

/// Separating words kept, newest first.
const WITNESSES: usize = 256;

/// How many repairs, first in the list, a question tries to split.
const ASKED: usize = 8;

/// A strongest repair of one cost.
#[derive(Debug, Clone)]
pub struct Member {
    /// The repair, as edited.
    pub formula: Formula,
    /// The same with negations pushed inwards and constants folded, when
    /// that is shorter.
    pub short: Formula,
    /// The share of the sample words that it accepts.
    pub accepts: f64,
    /// The share of the sample words on which it agrees with φ.
    pub agrees: f64,
    meaning: Ref,
}

/// The repairs of one edit cost.
#[derive(Debug, Default)]
pub struct Tier {
    /// The strongest repairs, strongest first on the sample.
    pub members: Vec<Member>,
    /// Formulas on which the back end gave no verdict.
    pub undecided: Vec<Formula>,
    /// Edits of this cost looked at. Some write the same formula.
    pub trees: usize,
    /// Whether every formula of this cost was looked at.
    pub whole: bool,
    /// Questions that neither the tableau nor Spot decided. Each is read as
    /// *not implied* or *not settled*, so the members can hold a formula that
    /// another implies or that is trivial.
    pub unsure: usize,
}

/// Counts of the solver's work.
#[derive(Debug, Default, Clone, Copy)]
pub struct Stats {
    /// Formulas of different meaning compared with the known runs.
    pub meanings: usize,
    /// Those that no known run refuted at the start of their tier.
    pub candidates: usize,
    /// Questions M ⊨ ψ.
    pub checks: usize,
    /// Implications that splitting did not prove ([`Implies::below`]).
    pub implications: usize,
}

struct Candidate {
    tree: Ref,
    meaning: Ref,
    /// Per sample word, whether it is accepted.
    print: Vec<u64>,
    /// Whether it is no new repair, because the first letter of a run settles
    /// it or because a repair implies it. What it implies is none either.
    spent: bool,
    /// How many candidates it has discarded.
    hits: u32,
}

impl Candidate {
    /// The number of sample words that it accepts.
    fn accepted(&self) -> u32 {
        self.print.iter().map(|p| p.count_ones()).sum()
    }

    /// Whether every sample word that it accepts is one that `other` does.
    fn within(&self, other: &Candidate) -> bool {
        self.print
            .iter()
            .zip(&other.print)
            .all(|(a, b)| a & !b == 0)
    }
}

/// What is known of a model before the search.
#[derive(Debug, Clone)]
pub struct Model {
    /// Its atoms, which repairs are over.
    pub atoms: Vec<Arc<str>>,
    /// The semantics of its runs.
    pub semantics: Semantics,
    /// Sets of atoms of which at most one holds in a letter.
    pub groups: Vec<Vec<Arc<str>>>,
    /// Some of its runs.
    pub runs: Vec<Lasso>,
    /// Words that a repair must reject. They are not runs of M.
    pub negatives: Vec<Lasso>,
    /// Every letter that starts a run, or none when they are not known.
    pub initial: BTreeSet<Valuation>,
}

/// Finds repairs of one φ on one model, which `check` answers for.
pub struct Solver<F> {
    edits: Edits,
    names: Vec<Arc<str>>,
    semantics: Semantics,
    /// Sets of atoms of which at most one holds in a letter of M.
    groups: Vec<Vec<u8>>,
    check: F,
    known: Vec<Word>,
    negatives: Vec<Word>,
    /// Every letter that starts a run, or none when they are not known.
    initial: Vec<Vec<bool>>,
    /// The strongest repairs of the costs done, and what they spent.
    front: Vec<Candidate>,
    witnesses: Vec<Word>,
    seen: HashSet<Ref>,
    cost: usize,
    /// When to stop. A tier past it is not `whole`.
    pub deadline: Option<Instant>,
    /// The most formulas to keep. A tier that needs more is not `whole`.
    pub most: usize,
    /// The work done so far.
    pub stats: Stats,
}

impl<F: FnMut(&Formula) -> Verdict> Solver<F> {
    /// A solver for `phi` on `model`. `limits` bound each Spot exec.
    pub fn new(phi: &Formula, model: &Model, limits: Limits, check: F) -> Result<Self, String> {
        let names = model.atoms.clone();
        let at = |a: &Arc<str>| names.iter().position(|n| n == a).map(|i| i as u8);
        let mut seen = HashSet::new();
        let known: Vec<Word> = (model.runs.iter().map(|run| Word::from_lasso(run, &names)))
            .filter(|w| seen.insert(w.clone()))
            .collect();
        let groups: Vec<Vec<u8>> = (model.groups.iter())
            .map(|g| g.iter().filter_map(at).collect())
            .collect();
        let implies = Implies::new(&names, model.semantics, groups.clone(), limits);
        let bank = sample(&known, &groups, model.semantics, names.len());
        Ok(Solver {
            edits: Edits::new(phi, &names, implies, bank)?,
            groups,
            semantics: model.semantics,
            check,
            known,
            negatives: (model.negatives.iter())
                .map(|run| Word::from_lasso(run, &names))
                .collect(),
            initial: (model.initial.iter())
                .map(|letter| names.iter().map(|a| letter.contains(a)).collect())
                .collect(),
            front: Vec::new(),
            witnesses: Vec::new(),
            seen: HashSet::new(),
            cost: 0,
            deadline: None,
            most: usize::MAX,
            stats: Stats::default(),
            names,
        })
    }

    fn late(&self) -> bool {
        self.deadline.is_some_and(|d| Instant::now() >= d)
    }

    /// The strongest repairs of the next edit cost, from 0.
    pub fn tier(&mut self) -> Tier {
        let mut tier = Tier {
            whole: true,
            ..Tier::default()
        };
        let deadline = self.deadline;
        let late = || deadline.is_some_and(|d| Instant::now() >= d);
        if self.cost > 0 {
            let bank = sample(&self.known, &self.groups, self.semantics, self.names.len());
            self.edits.follow(bank, &self.known);
        }
        if self.cost > 1 {
            tier.whole = self.edits.store(self.most, late);
        }
        // The repairs of the costs before, and then those of this one.
        let mut found = std::mem::take(&mut self.front);
        let before = found.len();
        // The sample changes as runs are found, and prints compare only on one.
        for m in &mut found {
            m.print = self.edits.print(m.meaning);
        }
        // The one that implied a candidate last is the likeliest to again.
        let mut order: Vec<usize> = (0..before).collect();
        let mut cursor = Cursor::default();
        while tier.whole && !cursor.whole {
            let near = match self.cost {
                0 => {
                    (cursor.looked, cursor.whole) = (1, true);
                    vec![self.edits.phi()]
                }
                _ => {
                    let mut busy = order.clone();
                    busy.sort_by_key(|&i| std::cmp::Reverse(found[i].hits));
                    let busy: Vec<Ref> = (busy.iter().take(BUSY))
                        .map(|&i| found[i].meaning)
                        .collect();
                    self.edits.holding(&mut cursor, BATCH, &busy, late)
                }
            };
            self.solve(&near, &mut found, &mut order, &mut tier);
            tier.whole &= !late();
        }
        tier.trees = cursor.looked;
        self.cost += 1;
        // One can be implied by a later one of another batch, or of its own
        // when the sample ties them.
        let (mut members, spent): (Vec<_>, Vec<_>) =
            (found.drain(before..)).partition(|c| !c.spent);
        let mut i = 0;
        while i < members.len() {
            let implied = (i + 1..members.len()).any(|j| {
                self.implies(&members[j], &members[i]).unwrap_or_else(|| {
                    tier.unsure += 1;
                    false
                })
            });
            match implied {
                true => drop(members.remove(i)),
                false => i += 1,
            }
        }
        members.sort_by_key(Candidate::accepted);
        found.extend(spent);
        let phi = self.edits.print(self.edits.phi().means);
        let share = |n: u32| f64::from(n) / (8 * SAMPLE) as f64;
        tier.members = (members.iter())
            .map(|m| Member {
                formula: self.edits.formula(m.tree),
                short: self.short(m),
                accepts: share(m.accepted()),
                agrees: 1.0
                    - share(
                        (m.print.iter().zip(&phi))
                            .map(|(a, b)| (a ^ b).count_ones())
                            .sum(),
                    ),
                meaning: m.meaning,
            })
            .collect();
        found.extend(members);
        self.front = found;
        tier
    }

    /// Adds to `found` those of `near` that nothing in it implies and that M
    /// satisfies. `order` has the places in `found`, the busiest first.
    fn solve(
        &mut self,
        near: &[Elem],
        found: &mut Vec<Candidate>,
        order: &mut Vec<usize>,
        tier: &mut Tier,
    ) {
        let mut candidates = self.candidates(near, tier);
        // Of those that mean the same, the shortest comes first and stays.
        candidates.sort_by_key(|c| (c.accepted(), self.edits.size(c.tree)));
        for mut c in candidates {
            if self.late() {
                tier.whole = false;
                break;
            }
            if self.refuted(c.meaning) {
                continue;
            }
            let quick = order.iter().position(|&i| {
                found[i].within(&c) && self.edits.below(found[i].meaning, c.meaning)
            });
            if let Some(i) = quick {
                found[order[i]].hits += 1;
                order[..=i].rotate_right(1);
                continue;
            }
            let mut sure = |holds: Option<bool>| {
                tier.unsure += usize::from(holds.is_none());
                holds == Some(true)
            };
            c.spent = (order.iter().filter(|&&i| !found[i].spent))
                .any(|&i| sure(self.implies(&found[i], &c)))
                || sure(self.settled(c.meaning));
            if !c.spent {
                self.stats.checks += 1;
                let formula = self.edits.formula(c.tree);
                match (self.check)(&formula) {
                    Verdict::Holds => {}
                    Verdict::Fails(run) => {
                        self.known.insert(0, Word::from_lasso(&run, &self.names));
                        continue;
                    }
                    Verdict::Unknown(_) => {
                        tier.undecided.push(formula);
                        continue;
                    }
                }
            }
            order.insert(0, found.len());
            found.push(c);
        }
    }

    /// The shortest way to write `m` at hand.
    fn short(&self, m: &Candidate) -> Formula {
        let inwards = self.edits.dag().formula(m.meaning, &self.names);
        let folded = match self.semantics {
            Semantics::Infinite => inwards.simplify(),
            // `X false` holds at the end of a finite word.
            Semantics::Finite => inwards,
        };
        let edited = self.edits.formula(m.tree);
        match size(&folded) < size(&edited) {
            true => folded,
            false => edited,
        }
    }

    /// The trees of a new meaning that no known run refutes.
    fn candidates(&mut self, near: &[Elem], tier: &mut Tier) -> Vec<Candidate> {
        let mut out = Vec::new();
        for (i, &Elem { tree, means }) in near.iter().enumerate() {
            if i % 1024 == 0 && self.late() {
                tier.whole = false;
                break;
            }
            if !self.seen.insert(means) {
                continue;
            }
            self.stats.meanings += 1;
            let dag = self.edits.dag();
            let rejects = self.negatives.iter().all(|w| !w.satisfies(dag, means));
            if rejects && !self.refuted(means) {
                out.push(Candidate {
                    tree,
                    meaning: means,
                    print: self.edits.print(means),
                    spent: false,
                    hits: 0,
                });
            }
        }
        self.stats.candidates += out.len();
        out
    }

    /// A word on which some of `members` hold and others do not, among the
    /// first eight of them. The split is as even as can be by weight
    /// (after Eq. 3 of Mendoza et al., ICSE 2026, where every member weighs
    /// the same). Telling whether it is a run of M or a word to reject
    /// removes some. Splits are tried most even first, and those that an
    /// implication or an exclusion between two members rules out are not
    /// asked of the tableau. Atoms that the split does not need are false
    /// throughout. `None` when no two of them can be told apart.
    pub fn question(&mut self, members: &[Member]) -> Option<Lasso> {
        let refs: Vec<Ref> = members.iter().take(ASKED).map(|m| m.meaning).collect();
        let n = refs.len();
        let empty = |goal: &[Ref], edits: &mut Edits| matches!(edits.word(goal), Some(None));
        // implies[i][j]: no word has i and not j. apart[i][j]: none has both.
        let mut implies = vec![vec![false; n]; n];
        let mut apart = vec![vec![false; n]; n];
        for i in 0..n {
            for j in 0..n {
                if i != j {
                    implies[i][j] = empty(&[refs[i], refs[j].flip(true)], &mut self.edits);
                    apart[i][j] = j < i && empty(&[refs[i], refs[j]], &mut self.edits);
                    apart[j][i] |= apart[i][j];
                }
            }
        }
        let holds = |s: u32, i: usize| s >> i & 1 == 1;
        // The member at place i weighs 1 / (i + 1), so a split decides the
        // first places before the later ones.
        let weight = |s: u32, yes: bool| -> f64 {
            (0..n)
                .filter(|&i| holds(s, i) == yes)
                .map(|i| 1.0 / (i + 1) as f64)
                .sum()
        };
        let mut splits: Vec<u32> = (1..(1u32 << n) - 1).collect();
        splits.sort_by(|&s, &t| {
            let even = |s| weight(s, true).min(weight(s, false));
            even(t).total_cmp(&even(s))
        });
        for split in splits {
            let possible = (0..n).all(|i| {
                !holds(split, i)
                    || (0..n).all(|j| {
                        !(implies[i][j] && !holds(split, j)) && !(apart[i][j] && holds(split, j))
                    })
            });
            if !possible {
                continue;
            }
            let goal: Vec<Ref> = (0..n).map(|i| refs[i].flip(!holds(split, i))).collect();
            if let Some(Some(mut word)) = self.edits.word(&goal) {
                let dag = self.edits.dag();
                let mut keep: Vec<usize> = (0..self.names.len()).collect();
                for a in 0..self.names.len() {
                    let fewer: Vec<usize> = keep.iter().copied().filter(|&b| b != a).collect();
                    let simpler = word.clone().only(&fewer);
                    if goal.iter().all(|&r| simpler.satisfies(dag, r)) {
                        (word, keep) = (simpler, fewer);
                    }
                }
                return Some(word.lasso(&self.names));
            }
        }
        None
    }

    /// Whether a known run refutes `r`. The run moves to the front.
    fn refuted(&mut self, r: Ref) -> bool {
        let dag = self.edits.dag();
        match self.known.iter().position(|w| !w.satisfies(dag, r)) {
            Some(i) => {
                self.known[..=i].rotate_right(1);
                true
            }
            None => false,
        }
    }

    /// Whether the first letter of a run settles `r`: every letter that can
    /// start a run implies it. `None` when undecided.
    fn settled(&mut self, r: Ref) -> Option<bool> {
        let mut atoms = Vec::new();
        support(self.edits.dag(), r, &mut HashSet::new(), &mut atoms);
        let letters: BTreeSet<Vec<bool>> = match self.initial.is_empty() {
            // Unknown letters: only a formula that holds on every word.
            true => [Vec::new()].into(),
            false => (self.initial.iter())
                .map(|l| atoms.iter().map(|&a| l[a as usize]).collect())
                .collect(),
        };
        for letter in letters {
            let mut goal = vec![r.flip(true)];
            for (&a, holds) in atoms.iter().zip(letter) {
                goal.push(self.edits.atom(a).flip(!holds));
            }
            if self.edits.word(&goal)?.is_some() {
                return Some(false);
            }
        }
        Some(true)
    }

    /// Whether `a` implies `b` on words that keep the groups exclusive, or
    /// `None` when undecided.
    fn implies(&mut self, a: &Candidate, b: &Candidate) -> Option<bool> {
        if !a.within(b) {
            return Some(false);
        }
        let dag = self.edits.dag();
        let parts = |w: &Word| w.satisfies(dag, a.meaning) && !w.satisfies(dag, b.meaning);
        if let Some(i) = self.witnesses.iter().position(parts) {
            self.witnesses[..=i].rotate_right(1);
            return Some(false);
        }
        self.stats.implications += 1;
        if self.edits.proved(a.meaning, b.meaning) {
            return Some(true);
        }
        let goal = [a.meaning, b.meaning.flip(true)];
        let Some(word) = self.edits.word(&goal)? else {
            return Some(true);
        };
        self.witnesses.truncate(WITNESSES - 1);
        self.witnesses.insert(0, word);
        Some(false)
    }
}

/// Sample words over `n` atoms that keep `groups` exclusive.
fn sample(
    known: &[Word],
    groups: &[Vec<u8>],
    semantics: Semantics,
    n: usize,
) -> Vec<(Shape, Vec<u64>)> {
    let mut rng = Rng::new(7);
    (0..SAMPLE)
        .map(|i| {
            let start = match semantics {
                Semantics::Finite => 8,
                Semantics::Infinite => (i / 2 % 8) as u8,
            };
            let mut atoms = vec![0u64; n];
            for lane in 0..8 {
                let near = i % 2 == 1 && !known.is_empty() && n > 0;
                let mut word: Vec<u8> = match near {
                    true => known[rng.below(known.len())].head(),
                    // Each atom is rare, even, or common, since `G a` and
                    // `G b` agree on words where neither keeps holding.
                    false => (0..n)
                        .map(|_| {
                            let often = [0, 1, 4, 7, 8][rng.below(5)];
                            (0..8).fold(0, |w, p| w | u8::from(rng.below(8) < often) << p)
                        })
                        .collect(),
                };
                if near {
                    for _ in 0..1 + rng.below(3) {
                        word[rng.below(n)] ^= 1 << rng.below(8);
                    }
                }
                separate(&mut word, groups, &mut rng);
                for (all, one) in atoms.iter_mut().zip(word) {
                    *all |= u64::from(one) << (8 * lane);
                }
            }
            (Shape::Lanes { start }, atoms)
        })
        .collect()
}

/// Leaves one atom of each group at most at each position of `word`.
fn separate(word: &mut [u8], groups: &[Vec<u8>], rng: &mut Rng) {
    for group in groups {
        for p in 0..8 {
            let on: Vec<u8> = (group.iter().copied())
                .filter(|&a| word[a as usize] >> p & 1 == 1)
                .collect();
            if on.len() > 1 {
                let keep = on[rng.below(on.len())];
                on.iter()
                    .filter(|&&a| a != keep)
                    .for_each(|&a| word[a as usize] &= !(1 << p));
            }
        }
    }
}

/// The symbols of `f`.
fn size(f: &Formula) -> usize {
    match f.node() {
        Ltl::True | Ltl::False | Ltl::Atom(_) => 1,
        Ltl::Unary(_, a) => 1 + size(a),
        Ltl::Binary(_, a, b) => 1 + size(a) + size(b),
    }
}

/// Adds the atoms of `r` to `atoms`.
fn support(dag: &Dag, r: Ref, seen: &mut HashSet<usize>, atoms: &mut Vec<u8>) {
    if seen.insert(r.index()) {
        let node = dag.nodes()[r.index()];
        if let Node::Atom(a) = node {
            atoms.push(a);
        }
        node.map(|child| {
            support(dag, child, seen, atoms);
            child
        });
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use crate::oracle::traces::TraceSet;
    use crate::oracle::Backend;

    const LIMITS: Limits = Limits {
        timeout: Duration::from_secs(10),
        memory_bytes: 1 << 30,
    };

    /// The members of each tier up to `cost` for `phi` on a trace set.
    fn tiers(phi: &str, traces: &str, groups: &[&[&str]], cost: usize) -> Vec<Vec<String>> {
        let mut set = TraceSet::parse(traces).unwrap();
        let runs = set.runs().unwrap().to_vec();
        let model = Model {
            atoms: ["a", "b"].map(Arc::from).to_vec(),
            semantics: set.semantics(),
            groups: (groups.iter())
                .map(|g| g.iter().map(|&a| Arc::from(a)).collect())
                .collect(),
            initial: runs.iter().map(|r| r.prefix()[0].clone()).collect(),
            runs,
            negatives: set.negatives().to_vec(),
        };
        let check = |f: &Formula| set.check(f);
        let mut solver = Solver::new(&phi.parse().unwrap(), &model, LIMITS, check).unwrap();
        (0..=cost)
            .map(|_| {
                let tier = solver.tier();
                assert!(tier.whole && tier.unsure == 0 && tier.undecided.is_empty());
                tier.members.iter().map(|m| m.formula.to_string()).collect()
            })
            .collect()
    }

    #[test]
    fn a_wrong_atom_costs_one() {
        // Only b always holds.
        let traces = "semantics infinite\natoms a b\n+ 11 01 | 01\n+ 01 11 | 01\n";
        let found = tiers("G a", traces, &[], 1);
        assert!(found[0].is_empty());
        assert!(found[1].contains(&"G b".to_string()), "{found:?}");
        // F b is weaker, and `!G a` is not.
        assert!(!found[1].contains(&"F b".to_string()), "{found:?}");
    }

    #[test]
    fn a_repair_rejects_every_negative_word() {
        // Only b always holds, and a word where it does is not wanted.
        let traces = "semantics infinite\natoms a b\n+ 11 01 | 01\n+ 01 11 | 01\n- | 01\n";
        let found = tiers("G a", traces, &[], 1);
        assert_eq!(found[1], ["F a"]);
    }

    #[test]
    fn a_question_splits_the_repairs() {
        let traces = "semantics infinite\natoms a b\n+ 11 01 | 01\n+ 01 11 | 01\n";
        let mut set = TraceSet::parse(traces).unwrap();
        let runs = set.runs().unwrap().to_vec();
        let model = Model {
            atoms: ["a", "b"].map(Arc::from).to_vec(),
            semantics: set.semantics(),
            groups: Vec::new(),
            initial: runs.iter().map(|r| r.prefix()[0].clone()).collect(),
            runs,
            negatives: Vec::new(),
        };
        let phi = "G a".parse().unwrap();
        let mut solver = Solver::new(&phi, &model, LIMITS, |f: &Formula| set.check(f)).unwrap();
        let members: Vec<Member> = (0..3).flat_map(|_| solver.tier().members).collect();
        assert!(members.len() > 2, "{members:?}");
        let word = solver.question(&members).unwrap();
        let yes = (members.iter().take(ASKED))
            .filter(|m| word.satisfies(&m.formula))
            .count();
        assert!(
            yes > 0 && yes < members.len().min(ASKED),
            "{yes} of {members:?}"
        );
    }

    #[test]
    fn a_formula_that_holds_is_its_own_repair() {
        let traces = "semantics finite\natoms a b\n+ 01 01 10\n+ 10\n";
        let found = tiers("F a", traces, &[], 1);
        assert_eq!(found[0], ["F a"]);
        // What F a implies is left out at a higher cost.
        assert!(!found[1].contains(&"F F a".to_string()), "{found:?}");
    }

    #[test]
    fn no_repair_implies_a_later_one() {
        // The runs satisfy G(b -> G !a).
        let mut set = TraceSet::parse(
            "semantics infinite\natoms a b c\n\
             + 101 000 | 000 001 011\n+ 001 101 | 000 100 101\n\
             + 100 001 | 001 000 011\n+ 010 010 001 000 | 000\n\
             + 001 | 100 101 101 100\n+ 100 | 010 011\n+ | 100\n",
        )
        .unwrap();
        let runs = set.runs().unwrap().to_vec();
        let model = Model {
            atoms: ["a", "b", "c"].map(Arc::from).to_vec(),
            semantics: set.semantics(),
            groups: Vec::new(),
            initial: (runs.iter())
                .filter_map(|r| r.prefix().iter().chain(r.cycle()).next().cloned())
                .collect(),
            runs: runs[..1].to_vec(),
            negatives: Vec::new(),
        };
        let phi = "G(b -> G !c)".parse().unwrap();
        let mut solver = Solver::new(&phi, &model, LIMITS, |f: &Formula| set.check(f)).unwrap();
        (0..4).for_each(|_| drop(solver.tier()));
        let mut front = std::mem::take(&mut solver.front);
        front.retain(|c| !c.spent);
        for c in &mut front {
            c.print = solver.edits.print(c.meaning);
        }
        assert!(front.len() > 5);
        for (i, later) in front.iter().enumerate() {
            for early in &front[..i] {
                let text = |c: &Candidate| solver.edits.formula(c.tree).to_string();
                let pair = (text(early), text(later));
                // A word of the tableau or of Spot, not a stored witness.
                let goal = [early.meaning, later.meaning.flip(true)];
                let word = solver.edits.word(&goal);
                assert!(matches!(word, Some(Some(_))), "{pair:?}");
            }
        }
    }

    #[test]
    fn a_shorter_spelling_is_given_too() {
        let traces = "semantics infinite\natoms a b\n+ 11 01 | 01\n+ 01 11 | 01\n";
        let mut set = TraceSet::parse(traces).unwrap();
        let runs = set.runs().unwrap().to_vec();
        let model = Model {
            atoms: ["a", "b"].map(Arc::from).to_vec(),
            semantics: set.semantics(),
            groups: Vec::new(),
            initial: BTreeSet::new(),
            runs,
            negatives: Vec::new(),
        };
        let phi = "!F a".parse().unwrap();
        let mut solver = Solver::new(&phi, &model, LIMITS, |f: &Formula| set.check(f)).unwrap();
        // `G b` as written costs 3 moves.
        let found: Vec<(String, String)> = (0..3)
            .flat_map(|_| solver.tier().members)
            .map(|m| (m.formula.to_string(), m.short.to_string()))
            .collect();
        let want = ("!F !b".to_string(), "G b".to_string());
        assert!(found.contains(&want), "{found:?}");
    }

    #[test]
    fn what_the_first_letter_settles_is_no_repair() {
        let traces = "semantics infinite\natoms a b\n+ 10 01 | 01\n";
        let found = tiers("G a", traces, &[], 1);
        // `a` and `F a` hold at the first letter already.
        for text in ["a", "F a"] {
            assert!(!found[1].contains(&text.to_string()), "{found:?}");
        }
        assert!(found[1].contains(&"!G a".to_string()), "{found:?}");
    }

    #[test]
    fn a_group_removes_words() {
        let traces = "semantics infinite\natoms a b\n+ 10 | 10\n";
        let has = |groups: &[&[&str]]| {
            let found = tiers("G a", traces, groups, 2);
            assert_eq!(found[0], ["G a"]);
            found[2].contains(&"G !b".to_string())
        };
        // With a and b exclusive, G a implies G !b at a lower cost.
        assert!(has(&[]));
        assert!(!has(&[&["a", "b"]]));
    }

    #[test]
    fn past_the_deadline_a_tier_is_not_whole() {
        let model = Model {
            atoms: vec!["a".into()],
            semantics: Semantics::Infinite,
            groups: Vec::new(),
            runs: Vec::new(),
            negatives: Vec::new(),
            initial: BTreeSet::new(),
        };
        let phi = "a".parse().unwrap();
        let mut solver = Solver::new(&phi, &model, LIMITS, |_| Verdict::Holds).unwrap();
        solver.deadline = Some(Instant::now());
        assert!(!solver.tier().whole);
    }
}
