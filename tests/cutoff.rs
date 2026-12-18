//! End-to-end tests of [`set_cutoff`], the time by which a run's tool calls
//! are over: on one call, on the oracle's memo, on the counter's cache, on
//! the search, and on the output gate with its climb.
//!
//! The cutoff belongs to the process, so every test here holds [`TURN`].
//! The tests of the search and the gate skip, with a reason on stderr, when
//! `ltlfilt` or `ltl2tgba` is not on `PATH`.

mod common;

use std::process::Command;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use common::{have, parse};
use gawain::count::Counter;
use gawain::ltl::Formula;
use gawain::oracle::process::{cut_calls, past_cutoff, run, set_cutoff, Limits, RunError};
use gawain::oracle::{Backend, Lasso, Oracle, Semantics, Valuation, Verdict};
use gawain::search::{gate, gate_climbed, search, Budget, Params, Rng, RuleSet, Scored};

const LIMITS: Limits = Limits {
    timeout: Duration::from_secs(60),
    memory_bytes: 4 << 30,
};

static TURN: Mutex<()> = Mutex::new(());

/// The turn of one test, which leaves no cutoff behind.
struct Turn {
    _held: MutexGuard<'static, ()>,
}

fn turn() -> Turn {
    Turn {
        _held: TURN.lock().unwrap_or_else(PoisonError::into_inner),
    }
}

impl Drop for Turn {
    fn drop(&mut self) {
        set_cutoff(None);
    }
}

/// The model with one run, `a` at every step and `b` at none. At its
/// `cut_at`-th query the cutoff comes, and every later query has no answer,
/// as with a tool that the cutoff stops.
struct OneRun {
    asked: usize,
    cut_at: usize,
}

impl OneRun {
    fn oracle(cut_at: usize) -> Oracle<OneRun> {
        Oracle::memo_only(OneRun { asked: 0, cut_at })
    }
}

impl Backend for OneRun {
    fn check(&mut self, formula: &Formula) -> Verdict {
        self.asked += 1;
        if self.asked == self.cut_at {
            set_cutoff(Some(Instant::now()));
        }
        if past_cutoff() {
            return Verdict::Unknown("cut".into());
        }
        let a: Valuation = ["a".into()].into_iter().collect();
        let run = Lasso::new(vec![], vec![a]).unwrap();
        match run.satisfies(formula) {
            true => Verdict::Holds,
            false => Verdict::Fails(run),
        }
    }

    fn semantics(&self) -> Semantics {
        Semantics::Infinite
    }
}

#[test]
fn a_call_is_over_by_the_cutoff() {
    let _turn = turn();
    let sh = |script: &str| run(Command::new("sh").args(["-c", script]), "", LIMITS);
    let (before, started) = (cut_calls(), Instant::now());
    set_cutoff(Some(started + Duration::from_millis(200)));
    assert!(sh("exit 0").is_ok());
    assert!(matches!(sh("exec sleep 30"), Err(RunError::Cut)));
    assert!(started.elapsed() >= Duration::from_millis(200));
    assert!(matches!(sh("exit 0"), Err(RunError::Cut)));
    assert!(started.elapsed() < Duration::from_secs(5));
    assert_eq!(cut_calls() - before, 2);
    set_cutoff(None);
    assert!(sh("exit 0").is_ok());
}

/// The call runs on the Spot fork server where there is one.
#[test]
fn a_spot_call_is_cut() {
    let _turn = turn();
    if !have(&["ltl2tgba"], "a_spot_call_is_cut") {
        return;
    }
    // A deterministic automaton for this has 2^24 states.
    let hard = format!("F(a & {}b)\n", "X ".repeat(24));
    let call = |stdin| {
        run(
            Command::new("ltl2tgba").args(["-D", "-F", "-"]),
            stdin,
            LIMITS,
        )
    };
    let before = cut_calls();
    let started = Instant::now();
    set_cutoff(Some(started + Duration::from_millis(200)));
    assert!(matches!(call(&hard), Err(RunError::Cut)));
    assert!(started.elapsed() < Duration::from_secs(5));
    assert_eq!(cut_calls(), before + 1);
    set_cutoff(None);
    assert!(call("a\n").is_ok_and(|output| output.status.success()));
}

#[test]
fn a_cut_verdict_is_not_remembered() {
    let _turn = turn();
    let mut oracle = OneRun::oracle(1);
    let phi = parse("G a");
    assert!(matches!(oracle.check(&phi), Verdict::Unknown(_)));
    set_cutoff(None);
    assert!(matches!(oracle.check(&phi), Verdict::Holds));
}

#[test]
fn a_cut_count_is_not_remembered() {
    let _turn = turn();
    if !have(&["ltlf2dfa", "ltl2tgba"], "a_cut_count_is_not_remembered") {
        return;
    }
    let phi = parse("G (a -> X b)");
    let candidates = [parse("G (a -> F b)"), parse("F (a & b)")];
    for semantics in [Semantics::Finite, Semantics::Infinite] {
        let fresh = Counter::new(&phi, semantics, LIMITS).similarities(&candidates);
        assert!(fresh.iter().all(|&s| s > 0.0), "{fresh:?}");
        let mut counter = Counter::new(&phi, semantics, LIMITS);
        set_cutoff(Some(Instant::now()));
        assert_eq!(counter.similarities(&candidates), [0.0, 0.0]);
        assert_eq!(counter.drifts(&candidates), [None, None]);
        assert_eq!(counter.counts().failures, 0);
        set_cutoff(None);
        let before = counter.counts().translations;
        assert_eq!(counter.similarities(&candidates), fresh);
        // One batch, so the cut one does not read as a failed batch.
        assert_eq!(counter.counts().translations - before, 1);
    }
}

#[test]
fn a_cut_search_is_the_search_of_its_whole_generations() {
    let _turn = turn();
    if !have(
        &["ltlfilt", "ltl2tgba"],
        "a_cut_search_is_the_search_of_its_whole_generations",
    ) {
        return;
    }
    let phi = parse("G (a -> X b)");
    let run = |generations, cut_at| {
        set_cutoff(None);
        let mut oracle = OneRun::oracle(cut_at);
        let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
        let (population, _, budget) = search(
            &phi,
            &mut oracle,
            &mut counter,
            &Formula::tt(),
            Params::new(generations, 12),
            LIMITS,
            &mut Rng::new(7),
        );
        let population: Vec<_> = (population.into_iter())
            .map(|s| (s.formula, s.objectives))
            .collect();
        (population, budget)
    };
    let (cut, spent) = run(50, 40);
    assert!(spent.stopped && spent.discarded, "{spent:?}");
    let whole = spent.progress.len() - 1;
    assert!(whole > 0 && whole < 50, "{spent:?}");
    let (same, budget) = run(whole, usize::MAX);
    assert!(!budget.stopped && !budget.discarded, "{budget:?}");
    assert_eq!(cut, same);
    let counts = |b: &Budget| (b.bred, b.scored, b.archive);
    assert_eq!(counts(&spent), counts(&budget));
}

#[test]
fn a_cut_gate_keeps_every_proved_holder() {
    let _turn = turn();
    if !have(
        &["ltlfilt", "ltl2tgba"],
        "a_cut_gate_keeps_every_proved_holder",
    ) {
        return;
    }
    let phi = parse("G (a & b)");
    let scored = |text, status| Scored {
        formula: parse(text),
        objectives: vec![status, 0.5, 0.5],
    };
    // G a hides F a, which is weaker and drops no less of φ.
    let population = [scored("G a", 1.0), scored("F a", 1.0), scored("G b", 0.0)];
    let texts = |gate: &gawain::search::Gate| -> Vec<String> {
        (gate.repairs.iter().map(|r| r.formula.to_string())).collect()
    };
    let mut oracle = OneRun::oracle(usize::MAX);
    let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let tt = Formula::tt();
    let whole = gate(
        &phi,
        &population,
        &tt,
        &mut oracle,
        &mut counter,
        LIMITS,
        LIMITS,
    );
    assert_eq!(texts(&whole), ["G a"]);
    assert_eq!(whole.cut, Default::default());

    set_cutoff(Some(Instant::now()));
    let (cut, climbed) = gate_climbed(
        &phi,
        &population,
        &tt,
        &mut oracle,
        &mut counter,
        RuleSet::Peredur,
        LIMITS,
        LIMITS,
    );
    let mut kept = texts(&cut);
    kept.sort();
    assert_eq!(kept, ["F a", "G a"]);
    assert_eq!(climbed.steps, 0);
    let c = cut.cut;
    assert!(
        c.filter && c.unchecked_pairs > 0 && c.climb_stopped && c.climb_discarded,
        "{c:?}"
    );
    // Not flagged, as nothing proved it.
    assert!(cut.repairs.iter().all(|r| !r.weakening));
}
