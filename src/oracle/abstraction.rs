//! Tier 3a with a localisation abstraction in front: an over-approximation
//! M̂ of a RERS model that keeps only some of its components
//! ([`Model::explore_abstract`]), checked before the concrete structure M.
//!
//! Every run of M is a run of M̂, so a formula that holds on M̂ holds on M.
//! Each query translates ¬φ' once and checks the product with M̂ first. An
//! empty product proves M ⊨ φ'. Otherwise the concrete product decides, as
//! [`Explicit`](super::explicit::Explicit) does, and a concrete failure is
//! returned with its own lasso. When M̂ fails and M holds, M̂'s
//! counterexample was spurious, and one more component is kept and M̂
//! rebuilt. The verdicts therefore equal those of `Explicit` on every
//! query, so a seeded search takes the same course with or without this
//! back end. See "Localisation abstraction" in `docs/dev/oracle.md`.

use std::time::{Duration, Instant};

use super::explicit::{negation, verdict};
use super::process::Limits;
use super::{Backend, Verdict};
use crate::kripke::Kripke;
use crate::ltl::Formula;
use crate::rers::{Error, Model};

/// What the abstraction did over a run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AbstractionCounts {
    /// Queries that M̂ proved, with no concrete product.
    pub abstract_proofs: u64,
    /// Spurious counterexamples, each of which kept one more component.
    pub refinements: u64,
    /// Time spent in products with M̂ and in building it.
    pub abstract_time: Duration,
    /// The number of states of the latest M̂.
    pub abstract_states: usize,
}

/// A [`Backend`] for a RERS model that tries a localisation abstraction
/// before the concrete structure.
pub struct Abstraction {
    model: Model,
    concrete: Kripke,
    kept: Vec<bool>,
    /// M̂, or `None` once every component is kept, when M̂ is M.
    abstraction: Option<Kripke>,
    limits: Limits,
    counts: AbstractionCounts,
}

impl Abstraction {
    /// A back end for `model`, whose explored structure is `concrete`,
    /// that starts by keeping the components that record an action tested
    /// by one of `atoms`, the atoms of the original φ. `limits` apply to
    /// each `ltl2tgba` call.
    pub fn new<'a>(
        model: Model,
        concrete: Kripke,
        atoms: impl IntoIterator<Item = &'a str>,
        limits: Limits,
    ) -> Result<Self, Error> {
        let kept = model.recorders(atoms);
        Abstraction::keeping(model, concrete, kept, limits)
    }

    /// A back end that starts by keeping the components marked in `kept`.
    pub fn keeping(
        model: Model,
        concrete: Kripke,
        kept: Vec<bool>,
        limits: Limits,
    ) -> Result<Self, Error> {
        let mut backend = Abstraction {
            model,
            concrete,
            kept,
            abstraction: None,
            limits,
            counts: AbstractionCounts::default(),
        };
        backend.rebuild()?;
        Ok(backend)
    }

    /// The counts so far.
    pub fn counts(&self) -> AbstractionCounts {
        self.counts
    }

    /// Which components M̂ keeps now.
    pub fn kept(&self) -> &[bool] {
        &self.kept
    }

    /// Builds M̂ for the current `kept`, or drops it when every component
    /// is kept.
    fn rebuild(&mut self) -> Result<(), Error> {
        let started = Instant::now();
        self.abstraction = match self.kept.contains(&false) {
            true => Some(self.model.explore_abstract(&self.kept)?),
            false => None,
        };
        self.counts.abstract_states = (self.abstraction.as_ref())
            .unwrap_or(&self.concrete)
            .state_count();
        self.counts.abstract_time += started.elapsed();
        Ok(())
    }
}

impl Backend for Abstraction {
    fn check(&mut self, formula: &Formula) -> Verdict {
        let automaton = match negation(formula, self.limits) {
            Ok(automaton) => automaton,
            Err(reason) => return Verdict::Unknown(reason),
        };
        let Some(abstraction) = &self.abstraction else {
            return verdict(&self.concrete, &automaton);
        };
        let started = Instant::now();
        let on_abstraction = verdict(abstraction, &automaton);
        self.counts.abstract_time += started.elapsed();
        if on_abstraction == Verdict::Holds {
            self.counts.abstract_proofs += 1;
            return Verdict::Holds;
        }
        let concrete = verdict(&self.concrete, &automaton);
        if concrete == Verdict::Holds {
            // M̂'s counterexample is spurious: keep one more component.
            if let Some(next) = self.model.nearest_chaos(&self.kept) {
                self.kept[next] = true;
                self.counts.refinements += 1;
                if self.rebuild().is_err() {
                    // M̂ no longer explores; carry on with M alone.
                    self.abstraction = None;
                }
            }
        }
        concrete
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
        Abstraction::new(model, concrete, atoms.iter().copied(), limits).unwrap()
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
