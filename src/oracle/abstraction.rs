//! Tier 3a with a localisation abstraction in front: an over-approximation
//! M̂ of a RERS model that keeps only some of its components
//! ([`Model::explore_abstract`]), checked before the concrete structure M.
//!
//! Every run of M is a run of M̂, so a formula that holds on M̂ holds on M.
//! Each query translates ¬φ' once and checks its product with the M̂ that
//! keeps the components recording φ''s own atoms, its *support*. An empty
//! product proves M ⊨ φ'. Otherwise the concrete product decides, as
//! [`Explicit`](super::explicit::Explicit) does, and a concrete failure is
//! returned with its own lasso. The verdicts therefore equal those of
//! `Explicit` on every query, so a seeded search takes the same course with
//! or without this back end.
//!
//! Every M̂ explored is kept, keyed by its kept set, so no kept set is
//! explored twice. An M̂ with more than [`MAX_SHARE`] of M's states is not
//! used, since its product costs about as much as M's. See "Localisation
//! abstraction" in `docs/dev/oracle.md`, and `docs/dev/abstraction.md` for
//! the policies that were measured against this one and removed.

use std::collections::HashMap;
use std::time::{Duration, Instant};

use super::explicit::{negation, verdict};
use super::hoa::Automaton;
use super::process::Limits;
use super::{Backend, Verdict};
use crate::kripke::Kripke;
use crate::ltl::Formula;
use crate::rers::Model;

/// The largest M̂, as a share of M's states, that a query is checked on.
pub const MAX_SHARE: f64 = 0.5;

/// What the abstraction did over the queries so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AbstractionCounts {
    /// Queries that M̂ proved, so M was not checked.
    pub abstract_proofs: u64,
    /// Queries checked on some M̂.
    pub abstract_checks: u64,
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
    /// Each kept set explored, with its M̂, or `None` when it is not used.
    explored: HashMap<Vec<bool>, Option<Kripke>>,
    /// The largest M̂ used, as a share of M's states.
    max_share: f64,
    limits: Limits,
    counts: AbstractionCounts,
}

impl Abstraction {
    /// A back end over `model` and its explored structure `concrete`.
    pub fn new(model: Model, concrete: Kripke, limits: Limits) -> Self {
        Abstraction {
            model,
            concrete,
            explored: HashMap::new(),
            max_share: MAX_SHARE,
            limits,
            counts: AbstractionCounts::default(),
        }
    }

    /// The same back end, using an M̂ of up to `share` of M's states in
    /// place of [`MAX_SHARE`].
    pub fn with_max_share(mut self, share: f64) -> Self {
        self.max_share = share;
        self
    }

    /// The counts so far.
    pub fn counts(&self) -> AbstractionCounts {
        self.counts
    }

    /// The number of components of the model.
    pub fn components(&self) -> usize {
        self.model.component_count()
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

    /// Decides `formula`, given the automaton of its negation.
    pub fn decide(&mut self, formula: &Formula, negation: &Automaton) -> Verdict {
        let atoms = formula.atoms();
        let kept = self.model.recorders(atoms.iter().map(|a| &**a));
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
        verdict(&self.concrete, negation)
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

    fn backend() -> Abstraction {
        let model = Model::parse(MODEL).unwrap();
        let concrete = model.explore().unwrap();
        let limits = Limits {
            timeout: Duration::from_secs(10),
            memory_bytes: 1 << 30,
        };
        Abstraction::new(model, concrete, limits).with_max_share(1.0)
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
    fn each_query_meets_the_components_that_record_its_atoms() {
        if !have_ltl2tgba("each_query_meets_the_components_that_record_its_atoms") {
            return;
        }
        let mut b = backend();
        // After b only a and b follow, which M̂ proves with Proc0 and Proc1.
        let once: Formula = "G (p_b -> G (p_a | p_b))".parse().unwrap();
        assert_eq!(b.check(&once), Verdict::Holds);
        assert_eq!(b.counts().abstract_proofs, 1);
        assert_eq!(b.counts().kept_components, 2);
        // A query with the same support reuses its M̂.
        let again: Formula = "G (p_a -> F (p_a | p_b))".parse().unwrap();
        assert_eq!(b.check(&again), Verdict::Holds);
        assert_eq!(b.counts().abstractions, 1);
        assert_eq!(b.counts().abstract_proofs, 2);
    }

    #[test]
    fn m_decides_what_its_abstraction_fails() {
        if !have_ltl2tgba("m_decides_what_its_abstraction_fails") {
            return;
        }
        let mut b = backend();
        // Concretely Proc2 must take its silent `go` before it can send
        // `h`, so b is never the second action. M̂ keeps Proc1 alone, and
        // with Proc2 chaos it may send at once, so M̂ fails this and M
        // proves it.
        let not_second: Formula = "X !p_b".parse().unwrap();
        assert_eq!(b.check(&not_second), Verdict::Holds);
        assert_eq!(b.counts().abstract_checks, 1);
        assert_eq!(b.counts().abstract_proofs, 0);
        assert_eq!(b.counts().kept_components, 1);
        assert_eq!(b.counts().abstract_states, 4);
        // A formula that fails on M fails with M's own lasso: the run that
        // loops on `a` never records b.
        let eventually: Formula = "F p_b".parse().unwrap();
        let Verdict::Fails(lasso) = b.check(&eventually) else {
            panic!("F p_b holds");
        };
        assert!(!lasso.satisfies(&eventually));
        assert_eq!(b.counts().abstract_proofs, 0);
    }
}
