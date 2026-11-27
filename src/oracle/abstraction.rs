//! Tier 3a with a localisation abstraction in front: an over-approximation
//! M̂ of a RERS model that keeps only some of its components
//! ([`Model::explore_abstract`]), checked before the concrete structure M.
//!
//! Every run of M is a run of M̂, so a formula that holds on M̂ holds on M.
//! Each query translates ¬φ' once and checks the product with M̂ first. An
//! empty product proves M ⊨ φ'. Otherwise the concrete product decides, as
//! [`Explicit`](super::explicit::Explicit) does, and a concrete failure is
//! returned with its own lasso. The verdicts therefore equal those of
//! `Explicit` on every query, so a seeded search takes the same course with
//! or without this back end.
//!
//! A [`Policy`] chooses which M̂ a query meets and whether a spurious
//! counterexample (M̂ fails, M holds) keeps one more component. Every M̂
//! explored is kept, keyed by its kept set, so no kept set is explored
//! twice. An M̂ with more than [`MAX_SHARE`] of M's states is not used, since
//! its product costs about as much as M's. See "Localisation abstraction"
//! in `docs/dev/oracle.md`.

use std::collections::HashMap;
use std::time::{Duration, Instant};

use super::explicit::{negation, verdict};
use super::hoa::Automaton;
use super::process::Limits;
use super::{Backend, Verdict};
use crate::kripke::Kripke;
use crate::ltl::Formula;
use crate::rers::{Error, Model};

/// The largest M̂, as a share of M's states, that a query is checked on.
pub const MAX_SHARE: f64 = 0.5;

/// Which abstraction each query meets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Policy {
    /// One kept set for every query, started from the components that
    /// record φ's atoms and grown by one component on each spurious
    /// counterexample.
    Shared,
    /// For each query, the components that record the query's own atoms,
    /// with no refinement.
    Support,
    /// As [`Policy::Support`], but each support's kept set grows by one
    /// component on a spurious counterexample, apart from the others.
    SupportRefined,
    /// As [`Policy::Support`], but when an M̂ fails, the same query climbs
    /// to the next kept set ([`Model::nearest_chaos`]) until an M̂ proves it
    /// or the next M̂ is too large, and only then checks M. No query's kept
    /// set changes for later queries.
    Ladder,
}

/// What the abstraction did over the queries so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AbstractionCounts {
    /// Queries that M̂ proved, so M was not checked.
    pub abstract_proofs: u64,
    /// Queries checked on some M̂.
    pub abstract_checks: u64,
    /// Spurious counterexamples that kept one more component.
    pub refinements: u64,
    /// Kept sets explored.
    pub abstractions: u64,
    /// Time in M̂ products and explorations.
    pub abstract_time: Duration,
    /// The states of the largest M̂ explored.
    pub abstract_states: usize,
    /// The components kept in the largest kept set used.
    pub kept_components: usize,
}

/// The explicit back end with a localisation abstraction in front.
pub struct Abstraction {
    model: Model,
    concrete: Kripke,
    policy: Policy,
    /// The kept set of [`Policy::Shared`].
    shared: Vec<bool>,
    /// The kept set of each support under [`Policy::SupportRefined`].
    refined: HashMap<Vec<bool>, Vec<bool>>,
    /// Each kept set explored, with its M̂, or `None` when it is not used.
    explored: HashMap<Vec<bool>, Option<Kripke>>,
    /// The largest M̂ used, as a share of M's states.
    max_share: f64,
    limits: Limits,
    counts: AbstractionCounts,
}

impl Abstraction {
    /// A back end over `model` and its explored structure `concrete`,
    /// whose [`Policy::Shared`] kept set starts from the components that
    /// record `atoms` (the atoms of φ).
    pub fn new<'a>(
        model: Model,
        concrete: Kripke,
        atoms: impl IntoIterator<Item = &'a str>,
        policy: Policy,
        limits: Limits,
    ) -> Result<Self, Error> {
        let kept = model.recorders(atoms);
        let mut backend = Abstraction::keeping(model, concrete, kept, limits)?;
        backend.policy = policy;
        Ok(backend)
    }

    /// A [`Policy::Shared`] back end whose kept set starts as `kept`.
    pub fn keeping(
        model: Model,
        concrete: Kripke,
        kept: Vec<bool>,
        limits: Limits,
    ) -> Result<Self, Error> {
        let mut backend = Abstraction {
            model,
            concrete,
            policy: Policy::Shared,
            shared: kept.clone(),
            refined: HashMap::new(),
            explored: HashMap::new(),
            max_share: MAX_SHARE,
            limits,
            counts: AbstractionCounts::default(),
        };
        backend.explore(&kept);
        Ok(backend)
    }

    /// The same back end, using an M̂ of up to `share` of M's states in
    /// place of [`MAX_SHARE`]. Its first M̂ is explored again under the new
    /// limit.
    pub fn with_max_share(mut self, share: f64) -> Self {
        self.max_share = share;
        self.explored.clear();
        self.counts = AbstractionCounts::default();
        let kept = self.shared.clone();
        self.explore(&kept);
        self
    }

    /// The counts so far.
    pub fn counts(&self) -> AbstractionCounts {
        self.counts
    }

    /// The kept set of [`Policy::Shared`].
    pub fn kept(&self) -> &[bool] {
        &self.shared
    }

    /// The number of components of the model.
    pub fn components(&self) -> usize {
        self.shared.len()
    }

    /// Explores `kept` unless it has been, and records it.
    fn explore(&mut self, kept: &[bool]) {
        if self.explored.contains_key(kept) {
            return;
        }
        let started = Instant::now();
        let limit = self.max_share * self.concrete.state_count() as f64;
        let abstraction = match kept.contains(&false) {
            true => self.model.explore_abstract(kept).ok(),
            false => None,
        };
        let abstraction = abstraction.filter(|a| a.state_count() as f64 <= limit);
        if let Some(a) = &abstraction {
            self.counts.abstractions += 1;
            self.counts.abstract_states = self.counts.abstract_states.max(a.state_count());
            let n = kept.iter().filter(|&&k| k).count();
            self.counts.kept_components = self.counts.kept_components.max(n);
        }
        self.explored.insert(kept.to_vec(), abstraction);
        self.counts.abstract_time += started.elapsed();
    }

    /// The support of `formula` and the kept set it meets under the policy.
    fn kept_for(&self, formula: &Formula) -> (Vec<bool>, Vec<bool>) {
        if self.policy == Policy::Shared {
            return (Vec::new(), self.shared.clone());
        }
        let atoms = formula.atoms();
        let support = self.model.recorders(atoms.iter().map(|a| &**a));
        let kept = match self.policy {
            Policy::SupportRefined => self.refined.get(&support).unwrap_or(&support).clone(),
            _ => support.clone(),
        };
        (support, kept)
    }

    /// Decides `formula`, given the automaton of its negation.
    pub fn decide(&mut self, formula: &Formula, negation: &Automaton) -> Verdict {
        let (support, kept) = self.kept_for(formula);
        if self.policy == Policy::Ladder {
            return self.climb(kept, negation);
        }
        self.explore(&kept);
        let Some(Some(abstraction)) = self.explored.get(&kept) else {
            return verdict(&self.concrete, negation);
        };
        let started = Instant::now();
        let on_abstraction = verdict(abstraction, negation);
        self.counts.abstract_time += started.elapsed();
        self.counts.abstract_checks += 1;
        if on_abstraction == Verdict::Holds {
            self.counts.abstract_proofs += 1;
            return Verdict::Holds;
        }
        let concrete = verdict(&self.concrete, negation);
        if concrete == Verdict::Holds && self.policy != Policy::Support {
            // M̂'s counterexample is spurious: keep one more component.
            if let Some(next) = self.model.nearest_chaos(&kept) {
                let mut grown = kept;
                grown[next] = true;
                self.counts.refinements += 1;
                self.explore(&grown);
                match self.policy {
                    Policy::Shared => self.shared = grown,
                    _ => {
                        self.refined.insert(support, grown);
                    }
                }
            }
        }
        concrete
    }
}

impl Abstraction {
    /// [`Policy::Ladder`]: tries `kept` and each larger kept set in turn.
    fn climb(&mut self, mut kept: Vec<bool>, negation: &Automaton) -> Verdict {
        loop {
            self.explore(&kept);
            let Some(Some(abstraction)) = self.explored.get(&kept) else {
                return verdict(&self.concrete, negation);
            };
            let started = Instant::now();
            let on_abstraction = verdict(abstraction, negation);
            self.counts.abstract_time += started.elapsed();
            self.counts.abstract_checks += 1;
            if on_abstraction == Verdict::Holds {
                self.counts.abstract_proofs += 1;
                return Verdict::Holds;
            }
            let Some(next) = self.model.nearest_chaos(&kept) else {
                return verdict(&self.concrete, negation);
            };
            kept[next] = true;
        }
    }
}

impl Backend for Abstraction {
    fn check(&mut self, formula: &Formula) -> Verdict {
        match negation(formula, self.limits) {
            Ok(automaton) => self.decide(formula, &automaton),
            Err(reason) => Verdict::Unknown(reason),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Proc0 loops on `a`. Proc1 records `b` once it has received `h` from
    /// Proc2, which hands it over when the environment offers `go`.
    const MODEL: &str = "\
mtype = { nop, a, b, h, go };
chan p0 = [0] of {mtype};
chan p1 = [0] of {mtype};
chan p2 = [0] of {mtype};
chan p2_1 = [0] of {mtype};
active proctype Environment()
{
  do
  :: p0 ! a
  :: p2 ! go
  od
}
chan act = [0] of {mtype};
mtype lastAction = nop;
active proctype Listener()
{
  atomic {
    do
    :: act ? lastAction ->
  step: skip
    od
  }
}
active proctype Proc0()
{
  int state = 0;
  do
  :: state == 0 ->
    atomic {
      if
      :: p0 ? a ->
        act ! a;
        state = 0;
      fi
    }
  od
}
active proctype Proc1()
{
  int state = 0;
  do
  :: state == 0 ->
    atomic {
      if
      :: p2_1 ? h ->
        act ! b;
        state = 1;
      fi
    }
  od
}
active proctype Proc2()
{
  int state = 0;
  do
  :: state == 0 ->
    atomic {
      if
      :: p2 ? go ->
        state = 1;
      fi
    }
  :: state == 1 ->
    atomic {
      if
      :: p2_1 ! h ->
        state = 2;
      fi
    }
  od
}
#define p_a\t (lastAction == a)
#define p_b\t (lastAction == b)
";

    fn backend(atoms: &[&str]) -> Abstraction {
        let model = Model::parse(MODEL).unwrap();
        let concrete = model.explore().unwrap();
        let limits = Limits {
            timeout: Duration::from_secs(10),
            memory_bytes: 1 << 30,
        };
        Abstraction::new(
            model,
            concrete,
            atoms.iter().copied(),
            Policy::Shared,
            limits,
        )
        .unwrap()
        .with_max_share(1.0)
    }

    #[test]
    fn it_starts_from_the_components_that_record_the_atoms() {
        let b = backend(&["p_b"]);
        assert_eq!(b.kept(), [false, true, false]);
        assert_eq!(b.counts().refinements, 0);
        // Every component kept: M̂ is M and is not built.
        let all = backend(&["p_a", "p_b"]);
        assert_eq!(all.kept(), [true, true, false]);
    }

    fn have_ltl2tgba(test: &str) -> bool {
        let on_path = std::env::var_os("PATH")
            .is_some_and(|p| std::env::split_paths(&p).any(|d| d.join("ltl2tgba").is_file()));
        if !on_path {
            eprintln!("skipping {test}: no ltl2tgba");
        }
        on_path
    }

    #[test]
    fn a_spurious_counterexample_keeps_one_more_component() {
        if !have_ltl2tgba("a_spurious_counterexample_keeps_one_more_component") {
            return;
        }
        let mut b = backend(&["p_b"]);
        assert_eq!(b.counts().abstract_states, 4);
        // After b only a and b follow, which M̂ proves with Proc1 alone.
        let once: Formula = "G (p_b -> G (p_a | p_b))".parse().unwrap();
        assert_eq!(b.check(&once), Verdict::Holds);
        assert_eq!(b.counts().abstract_proofs, 1);
        // Concretely Proc2 must take its silent `go` before it can send
        // `h`, so b is never the second action. With Proc2 chaos it may
        // send at once, so M̂ fails this and M proves it. The refinement
        // keeps Proc2, which shares p2_1 with Proc1, and not Proc0.
        let not_second: Formula = "X !p_b".parse().unwrap();
        assert_eq!(b.check(&not_second), Verdict::Holds);
        assert_eq!(b.counts().refinements, 1);
        assert_eq!(b.kept(), [false, true, true]);
        // A formula that fails on M fails with M's own lasso, and refines
        // nothing: the run that loops on `a` never records b.
        let eventually: Formula = "F p_b".parse().unwrap();
        let Verdict::Fails(lasso) = b.check(&eventually) else {
            panic!("F p_b holds");
        };
        assert!(!lasso.satisfies(&eventually));
        assert_eq!(b.counts().refinements, 1);
        assert_eq!(b.counts().abstract_proofs, 1);
    }
}
