//! End-to-end tests of the instance classes with nuXmv: `classify` on a
//! small model, and the `weaken` binary's exit status, for a proper, a
//! degenerate and an already-true property. Then the initial-state
//! predicate on nuXmv, and the gate dropping a repair that it implies and,
//! on a degenerate instance, ¬φ and a repair that implies it, unless φ is
//! unsatisfiable.
//!
//! Each test skips, with a reason on stderr, when a tool is missing.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use common::{have, parse};
use gawain::count::Counter;
use gawain::instance::{classify, initial, Instance};
use gawain::ltl::Formula;
use gawain::oracle::nuxmv::Nuxmv;
use gawain::oracle::process::Limits;
use gawain::oracle::{Oracle, Semantics, Verdict, Words};
use gawain::search::{gate, Scored};

const LIMITS: Limits = Limits {
    timeout: Duration::from_secs(120),
    memory_bytes: 4 << 30,
};

/// `a` is free and `b` never holds.
const MODEL: &str = "MODULE main
VAR
  a : boolean;
  b : boolean;
ASSIGN
  init(b) := FALSE; next(b) := b;
";
const ATOMS: &str = "a,b";
/// Fails on the runs where `a` drops, holds on the run where it never does.
const PROPER: &str = "G a";
/// Fails on every run.
const DEGENERATE: &str = "F b";
/// Holds on every run.
const SATISFIED: &str = "G !b";

fn write_model(name: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, MODEL).expect("write model");
    path
}

#[test]
fn classify_sorts_the_three_outcomes_on_nuxmv() {
    if !have(&["nuXmv"], "classify_sorts_the_three_outcomes_on_nuxmv") {
        return;
    }
    let model = write_model("instance-classify.smv");
    let cases = [
        (PROPER, Instance::Proper { unknown: vec![] }),
        (DEGENERATE, Instance::Degenerate),
        (SATISFIED, Instance::Satisfied),
    ];
    for (phi, expected) in cases {
        let backend = Nuxmv::new(&model, ATOMS.split(','), LIMITS);
        let mut oracle = Oracle::new(backend, Words::sample(ATOMS.split(','), 1), LIMITS);
        assert_eq!(classify(&parse(phi), &mut oracle), expected, "{phi}");
    }
}

#[test]
fn weaken_exits_by_instance_class() {
    if !have(&["nuXmv", "ltlfilt"], "weaken_exits_by_instance_class") {
        return;
    }
    let model = write_model("instance-weaken.smv");
    for (phi, code, class) in [
        (PROPER, 0, Some("proper")),
        (SATISFIED, 1, None),
        (DEGENERATE, 0, Some("degenerate")),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_weaken"))
            .arg("--model")
            .arg(&model)
            .args(["--atoms", ATOMS, "--ltl", phi])
            .args(["--seed", "1", "--generations", "1", "--population", "4"])
            .output()
            .expect("run weaken");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(code),
            "{phi}\n{stdout}\n{stderr}"
        );
        // Every instance but a satisfied one reaches the search.
        match class {
            Some(class) => assert!(stdout.contains(&format!("instance: {class}")), "{stdout}"),
            None => assert!(!stdout.contains("instance:"), "{stdout}"),
        }
    }
}

#[test]
fn initial_finds_the_start_of_a_nuxmv_model() {
    if !have(&["nuXmv"], "initial_finds_the_start_of_a_nuxmv_model") {
        return;
    }
    let model = write_model("instance-initial.smv");
    let backend = Nuxmv::new(&model, ATOMS.split(','), LIMITS);
    let mut oracle = Oracle::new(backend, Words::sample(ATOMS.split(','), 1), LIMITS);
    classify(&parse(PROPER), &mut oracle);
    // `a` starts free and `b` starts false.
    let init = initial(&parse("a & b").atoms(), &mut oracle).expect("an initial predicate");
    let letters = [parse("(!a & !b) | (a & !b)"), parse("(a & !b) | (!a & !b)")];
    assert!(letters.contains(&init), "{init}");
}

/// `x` alternates from FALSE.
const TOGGLE: &str = "MODULE main
VAR x : boolean;
ASSIGN init(x) := FALSE; next(x) := !x;
DEFINE p := x;
";

#[test]
fn the_gate_drops_a_repair_true_at_the_start_only_with_init() {
    let test = "the_gate_drops_a_repair_true_at_the_start_only_with_init";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("instance-toggle.smv");
    std::fs::write(&path, TOGGLE).expect("write model");
    let backend = Nuxmv::new(&path, ["p"], LIMITS);
    let mut oracle = Oracle::new(backend, Words::sample(["p"], 1), LIMITS);
    let phi = parse("G p");
    assert_eq!(classify(&phi, &mut oracle), Instance::Degenerate);
    let init = initial(&phi.atoms(), &mut oracle).expect("an initial predicate");
    assert_eq!(init, parse("!p"));
    // `G p | !p` holds only because p starts false; `F p` holds because p
    // later rises. Neither implies the other. `F !p` is ¬φ and `!p`
    // implies it, so both share no behaviour with φ and drop.
    let population: Vec<Scored> = ["G p | !p", "F p", "F !p", "!p"]
        .iter()
        .map(|text| {
            let formula = parse(text);
            assert_eq!(oracle.check(&formula), Verdict::Holds, "{text}");
            Scored {
                formula,
                objectives: vec![1.0, 0.5, 0.5],
            }
        })
        .collect();
    let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let mut kept = |invariant: &Formula| -> Vec<String> {
        let outcome = gate(
            &phi,
            &population,
            invariant,
            &mut oracle,
            &mut counter,
            LIMITS,
            LIMITS,
        );
        assert!(outcome.errors.is_empty(), "{:?}", outcome.errors);
        let mut kept: Vec<String> = (outcome.repairs.iter())
            .map(|r| r.formula.to_string())
            .collect();
        kept.sort();
        kept
    };
    assert_eq!(kept(&Formula::tt()), ["F p", "G p | !p"]);
    assert_eq!(kept(&init), ["F p"]);
}

#[test]
fn the_gate_keeps_repairs_of_an_unsatisfiable_phi() {
    let test = "the_gate_keeps_repairs_of_an_unsatisfiable_phi";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("instance-toggle-unsat.smv");
    std::fs::write(&path, TOGGLE).expect("write model");
    let backend = Nuxmv::new(&path, ["p"], LIMITS);
    let mut oracle = Oracle::new(backend, Words::sample(["p"], 1), LIMITS);
    // φ has no model, so ¬φ is valid and every candidate implies it. Both
    // holders stay, though `F !p` would drop under a satisfiable φ.
    let phi = parse("G p & F !p");
    let population: Vec<Scored> = ["F p", "F !p"]
        .iter()
        .map(|text| Scored {
            formula: parse(text),
            objectives: vec![1.0, 0.5, 0.5],
        })
        .collect();
    let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let outcome = gate(
        &phi,
        &population,
        &Formula::tt(),
        &mut oracle,
        &mut counter,
        LIMITS,
        LIMITS,
    );
    assert!(outcome.errors.is_empty(), "{:?}", outcome.errors);
    assert!(outcome.phi_unsatisfiable);
    let mut kept: Vec<String> = (outcome.repairs.iter())
        .map(|r| r.formula.to_string())
        .collect();
    kept.sort();
    assert_eq!(kept, ["F !p", "F p"]);
}
