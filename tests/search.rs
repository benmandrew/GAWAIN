//! End-to-end tests of the repair search: the monotone rewrite moves the
//! way it says (checked by Spot), the output gate keeps one maximal set of
//! repairs and flags the weakenings among them, and the `weaken` binary
//! finds repairs that a direct nuXmv check and Spot confirm, on a small
//! model and on LMCS-2006 abp4 `p2false`. A stronger repair hides a weaker
//! one only when it drops no more of φ. `search_bench --search random`,
//! the random-mutation baseline, finds such repairs too, reproducibly, on
//! the same budget as the genetic search. The validity filter keeps a
//! holder that φ does not imply. Maximality demotion demotes a strictly
//! implied holder, the output climb reaches strict strengthenings of a
//! repair that keep φ ∧ r, and `search_bench` runs with the three order
//! arms on.
//!
//! Each test skips, with a reason on stderr, when a tool or the benchmark
//! data is missing.

mod common;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

use common::{formula, have, parse};
use gawain::count::Counter;
use gawain::ltl::{BinaryOp, Formula};
use gawain::oracle::nuxmv::{exclusive_groups, Nuxmv};
use gawain::oracle::process::Limits;
use gawain::oracle::{implications, Backend, Oracle, Semantics, Verdict, Words};
use gawain::search::{
    drop_valid, gate, gate_climbed, invariant, monotone_outcomes, monotone_rewrite, vacuity,
    Demoter, Direction, Rng, RuleSet, Scored, Vacuity, VacuityCounts, STATUS,
};

const LIMITS: Limits = Limits {
    timeout: Duration::from_secs(120),
    memory_bytes: 4 << 30,
};

fn say(text: &str) {
    let _ = writeln!(std::io::stderr(), "{text}");
}

#[test]
fn monotone_rewrites_move_the_way_they_say() {
    if !have(&["ltlfilt"], "monotone_rewrites_move_the_way_they_say") {
        return;
    }
    let names = ["a", "b", "c"];
    let atoms: Vec<std::sync::Arc<str>> = names.iter().map(|&n| n.into()).collect();
    let mut gen = common::Rng(0x005E_ED0F_0DD5);
    let mut rng = Rng::new(17);
    let mut weak = Vec::new();
    let mut strong = Vec::new();
    for i in 0..1200 {
        let subject = formula(&mut gen, 4, &names);
        if i % 2 == 0 {
            let child = monotone_rewrite(
                &subject,
                Direction::Weaken,
                &atoms,
                RuleSet::Peredur,
                &mut rng,
            );
            weak.push((subject, child));
        } else {
            let child = monotone_rewrite(
                &subject,
                Direction::Strengthen,
                &atoms,
                RuleSet::Peredur,
                &mut rng,
            );
            strong.push((child, subject));
        }
    }
    let pairs: Vec<(Formula, Formula)> = weak.into_iter().chain(strong).collect();
    let refs: Vec<_> = pairs.iter().map(|(p, q)| (p, q)).collect();
    let proved = implications(&refs, Semantics::Infinite, LIMITS).expect("the batch answers");
    for ((stronger, weaker), proved) in pairs.iter().zip(&proved) {
        assert!(proved, "{stronger} does not imply {weaker}");
    }
    say(&format!(
        "monotone: {} rewrites, all in their direction",
        pairs.len()
    ));
}

#[test]
fn every_ordered_outcome_moves_the_way_it_says() {
    if !have(&["ltlfilt"], "every_ordered_outcome_moves_the_way_it_says") {
        return;
    }
    // Each shape an order-guided rule matches, at the root, under `!` and
    // in an antecedent, then random formulas.
    let shapes = [
        "F (a & b)",
        "G a & F b",
        "F a & G b",
        "F a & F b",
        "a & X b",
        "a | X b",
        "a R b",
        "a R F b",
        "a U b",
        "a W b",
        "a U G b",
        "a W G b",
        "G (a U b)",
        "G (a W b)",
        "F (a R b)",
        "F (a W b)",
        "F a W F b",
        "F G a",
        "G F a",
    ];
    let mut subjects: Vec<Formula> = Vec::new();
    for shape in shapes {
        subjects.push(parse(shape));
        subjects.push(parse(&format!("!({shape})")));
        subjects.push(parse(&format!("({shape}) -> c")));
    }
    let names = ["a", "b", "c"];
    let mut gen = common::Rng(0x0DDE_0F0D_E2ED);
    subjects.extend((0..150).map(|_| formula(&mut gen, 3, &names)));
    let literal = parse("!c");
    let mut pairs = Vec::new();
    for subject in &subjects {
        for child in monotone_outcomes(subject, Direction::Weaken, RuleSet::Ordered, &literal) {
            pairs.push((subject.clone(), child));
        }
        for child in monotone_outcomes(subject, Direction::Strengthen, RuleSet::Ordered, &literal) {
            pairs.push((child, subject.clone()));
        }
    }
    let refs: Vec<_> = pairs.iter().map(|(p, q)| (p, q)).collect();
    let proved = implications(&refs, Semantics::Infinite, LIMITS).expect("the batch answers");
    for ((stronger, weaker), proved) in pairs.iter().zip(&proved) {
        assert!(proved, "{stronger} does not imply {weaker}");
    }
    say(&format!(
        "ordered: {} outcomes of {} subjects, all in their direction",
        pairs.len(),
        subjects.len()
    ));
}

fn scored(text: &str, holds: bool, phi: &Formula) -> Scored {
    let formula = parse(text);
    let similarity = formula.syntactic_similarity(phi);
    Scored {
        formula,
        objectives: vec![f64::from(u8::from(holds)), similarity, similarity],
    }
}

/// An oracle over the model at `name`, written from `text`.
fn oracle_on(name: &str, text: &str, atoms: &[&str]) -> Oracle<Nuxmv> {
    let backend = Nuxmv::new(write_model(name, text), atoms, LIMITS);
    Oracle::new(backend, Words::sample(atoms.iter().copied(), 1), LIMITS)
}

#[test]
fn the_gate_keeps_maximal_repairs_and_flags_weakenings() {
    if !have(
        &["nuXmv", "ltlfilt", "ltl2tgba"],
        "the_gate_keeps_maximal_repairs_and_flags_weakenings",
    ) {
        return;
    }
    // Both atoms are free, so no candidate below is vacuous on the model.
    let mut oracle = oracle_on(
        "free.smv",
        "MODULE main\nVAR a : boolean; b : boolean;\n",
        &["a", "b"],
    );
    let phi = parse("G (a -> X b)");
    let population = [
        // Implied by the next one, so not maximal.
        scored("G (a -> F b)", true, &phi),
        scored("G (a -> X b | X X b)", true, &phi),
        // Equivalent to the previous one, as similar, and later in order.
        scored("G (a -> X X b | X b)", true, &phi),
        // Holds, but φ does not imply it: a repair, not a weakening.
        scored("F b", true, &phi),
        // Holds and φ implies it, but it is valid.
        scored("G (a -> X b | a)", true, &phi),
        // Implied by φ, but M does not satisfy it.
        scored("G (a -> X b | b)", false, &phi),
        scored("G (a -> F b)", true, &phi),
    ];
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
    let kept: Vec<(Formula, bool)> = (outcome.repairs.iter())
        .map(|r| (r.formula.clone(), r.weakening))
        .collect();
    assert_eq!(
        kept,
        [(parse("G (a -> X b | X X b)"), true), (parse("F b"), false)]
    );
    assert_eq!(outcome.repairs[0].vacuity, Vacuity::default());
}

#[test]
fn a_strong_repair_hides_a_weaker_one_only_at_no_greater_share() {
    let test = "a_strong_repair_hides_a_weaker_one_only_at_no_greater_share";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let mut oracle = oracle_on(
        "free.smv",
        "MODULE main\nVAR a : boolean; b : boolean;\n",
        &["a", "b"],
    );
    let phi = parse("G (a -> X b)");
    let population = [
        // A weakening, share 0, which G F b implies. G F b drops more of
        // φ, so it no longer hides it.
        scored("G (a -> F b)", true, &phi),
        // F b implies F (a | b). Under φ, G !b forces G !a, so both drop
        // the same runs of φ, and F b hides F (a | b). G F b drops more of
        // φ than F b, so F b stays.
        scored("F (a | b)", true, &phi),
        scored("F b", true, &phi),
        scored("G F b", true, &phi),
        // Valid, so never a repair.
        scored("F b | G !b", true, &phi),
    ];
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
    let mut kept: Vec<(String, bool)> = (outcome.repairs.iter())
        .map(|r| (r.formula.to_string(), r.weakening))
        .collect();
    kept.sort();
    let mut expected: Vec<(String, bool)> =
        [("F b", false), ("G (a -> F b)", true), ("G F b", false)]
            .iter()
            .map(|&(s, weakening)| (parse(s).to_string(), weakening))
            .collect();
    expected.sort();
    assert_eq!(kept, expected);
    let share = |s: &str| {
        let r = (outcome.repairs.iter())
            .find(|r| r.formula == parse(s))
            .expect("reported");
        r.drift.expect("counted").share
    };
    assert_eq!(share("G (a -> F b)"), 0.0);
    assert!(share("F b") < share("G F b"));
    // Four survivors: never more than every ordered pair.
    assert!(outcome.pruning_pairs <= 12, "{}", outcome.pruning_pairs);
}

#[test]
fn the_validity_filter_keeps_holders_that_phi_does_not_imply() {
    if !have(
        &["ltlfilt"],
        "the_validity_filter_keeps_holders_that_phi_does_not_imply",
    ) {
        return;
    }
    let phi = parse("G (a -> X b)");
    let population = || {
        vec![
            scored("G (a -> F b)", true, &phi),
            // Holds, but φ does not imply it.
            scored("F b", true, &phi),
            // Holds and φ implies it, but it is valid.
            scored("G (a -> X b | a)", true, &phi),
            // Fails, so Spot is not asked about it.
            scored("G b", false, &phi),
        ]
    };
    let statuses = |kept: Vec<Scored>| -> Vec<(String, f64)> {
        kept.iter()
            .map(|s| (s.formula.to_string(), s.objectives[STATUS]))
            .collect()
    };
    let kept = drop_valid(population(), &Formula::tt(), Semantics::Infinite, LIMITS);
    let text = |s: &str| parse(s).to_string();
    assert_eq!(
        statuses(kept),
        [
            (text("G (a -> F b)"), 1.0),
            (text("F b"), 1.0),
            (text("G b"), 0.0)
        ]
    );
}

/// A sender cycling through three states. `s_get & s_wait` never holds,
/// as two values of `sender.state` never do in abp4.
const CYCLE: &str = "MODULE main
VAR state : { get, send, wait };
ASSIGN
  init(state) := get;
  next(state) := case state = get : send; state = send : wait; TRUE : get; esac;
DEFINE
  s_get := state = get; s_send := state = send; s_wait := state = wait;
";

#[test]
fn the_gate_drops_validity_modulo_the_encoding_and_flags_vacuity() {
    if !have(
        &["nuXmv", "ltlfilt", "ltl2tgba"],
        "the_gate_drops_validity_modulo_the_encoding_and_flags_vacuity",
    ) {
        return;
    }
    let groups = exclusive_groups(CYCLE);
    let names: Vec<Vec<&str>> = groups
        .iter()
        .map(|g| g.iter().map(|a| &**a).collect())
        .collect();
    assert_eq!(names, [["s_get", "s_send", "s_wait"]]);
    let invariant = invariant(&groups);
    let mut oracle = oracle_on("cycle.smv", CYCLE, &["s_get", "s_send", "s_wait"]);
    let phi = parse("G (s_get -> X (s_send & s_get))");
    assert!(matches!(oracle.check(&phi), Verdict::Fails(_)));
    let population = [
        // Valid modulo the encoding: its antecedent never holds.
        scored("G (s_get & s_wait -> X s_get)", true, &phi),
        // Holds and is kept, but is vacuous in s_get: M satisfies
        // G X F s_send, since the cycle passes through send forever.
        scored("G (s_get -> X F s_send)", true, &phi),
        // The control: holds, and not vacuously.
        scored("G (s_get -> X s_send)", true, &phi),
    ];
    for candidate in &population {
        assert_eq!(oracle.check(&candidate.formula), Verdict::Holds);
    }
    // Without the invariant the first candidate is a repair.
    let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let plain = gate(
        &phi,
        &population,
        &Formula::tt(),
        &mut oracle,
        &mut counter,
        LIMITS,
        LIMITS,
    );
    assert!(plain
        .repairs
        .iter()
        .any(|r| r.formula == population[0].formula));
    let outcome = gate(
        &phi,
        &population,
        &invariant,
        &mut oracle,
        &mut counter,
        LIMITS,
        LIMITS,
    );
    assert!(outcome.errors.is_empty(), "{:?}", outcome.errors);
    let flags: Vec<(Formula, Vec<Formula>)> = outcome
        .repairs
        .iter()
        .map(|r| (r.formula.clone(), r.vacuity.subformulae.clone()))
        .collect();
    // G (s_get -> X s_send) implies the X F one, so only it is maximal;
    // ask the X F one directly.
    assert_eq!(flags, [(parse("G (s_get -> X s_send)"), vec![])]);
    let mut counts = VacuityCounts::default();
    let eventual = vacuity(&population[1].formula, &mut oracle, &mut counts);
    assert!(
        eventual.subformulae.contains(&parse("s_get")),
        "{eventual:?}"
    );
    assert_eq!(counts.unknowns, 0);
}

/// A request is acknowledged one step later, or two when `slow` holds, so
/// `G (req -> X ack)` fails on some runs and not on others.
const MODEL: &str = "MODULE main
VAR req : boolean; slow : boolean; ack : boolean; late : boolean;
ASSIGN
  init(ack) := FALSE; next(ack) := (req & !slow) | late;
  init(late) := FALSE; next(late) := req & slow;
";
const ATOMS: &str = "req,slow,ack,late";
const PHI: &str = "G (req -> X ack)";

fn weaken(
    model: &Path,
    atoms: &str,
    phi: &str,
    seed: u64,
    generations: u32,
    population: u32,
) -> Output {
    Command::new(env!("CARGO_BIN_EXE_weaken"))
        .arg("--model")
        .arg(model)
        .args(["--atoms", atoms, "--ltl", phi])
        .args(["--seed", &seed.to_string()])
        .args(["--generations", &generations.to_string()])
        .args(["--population", &population.to_string()])
        .output()
        .expect("run weaken")
}

/// The repairs the binary printed.
fn repairs(stdout: &str) -> Vec<Formula> {
    flagged(stdout)
        .into_iter()
        .map(|(formula, _)| formula)
        .collect()
}

/// Each repair line as (formula, vacuity column).
fn flagged(stdout: &str) -> Vec<(Formula, String)> {
    stdout
        .lines()
        .filter_map(|line| line.strip_prefix("repair\t"))
        .map(|rest| {
            let fields: Vec<&str> = rest.split('\t').collect();
            assert!(
                matches!(fields.len(), 7 | 8),
                "similarity, semantic, weakening, kept, share, vacuity, formula, simplified?: {rest}"
            );
            assert!(matches!(fields[2], "yes" | "no"), "{rest}");
            for score in &fields[3..5] {
                let score: f64 = score.parse().expect("a kept or share score");
                assert!((0.0..=1.0).contains(&score), "{rest}");
            }
            (parse(fields[6]), fields[5].to_string())
        })
        .collect()
}

/// Checks every repair again: nuXmv on the model, Spot that none is
/// valid.
fn confirm(model: &Path, atoms: &str, found: &[Formula]) {
    let mut direct = Nuxmv::new(model, atoms.split(','), LIMITS);
    for repair in found {
        assert_eq!(
            direct.check(repair),
            Verdict::Holds,
            "{repair} fails on the model"
        );
    }
    let tt = Formula::tt();
    let pairs: Vec<_> = found.iter().map(|r| (&tt, r)).collect();
    let proved = implications(&pairs, Semantics::Infinite, LIMITS).expect("the batch answers");
    for (repair, proved) in found.iter().zip(proved) {
        assert!(!proved, "{repair} is valid");
    }
}

/// Whether Spot proves `p` ⇒ `q`, for each pair.
fn implied(pairs: &[(&Formula, &Formula)]) -> Vec<bool> {
    implications(pairs, Semantics::Infinite, LIMITS).expect("the batch answers")
}

fn write_model(name: &str, text: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, text).expect("write model");
    path
}

#[test]
fn weaken_repairs_a_failing_property_reproducibly() {
    if !have(
        &["nuXmv", "ltlfilt"],
        "weaken_repairs_a_failing_property_reproducibly",
    ) {
        return;
    }
    let model = write_model("ack.smv", MODEL);
    let first = weaken(&model, ATOMS, PHI, 4, 30, 40);
    let stdout = String::from_utf8_lossy(&first.stdout).into_owned();
    assert!(
        first.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let found = repairs(&stdout);
    assert!(!found.is_empty(), "no repair:\n{stdout}");
    confirm(&model, ATOMS, &found);
    // ack starts FALSE and req is free, so Init has both letters with !ack,
    // and no repair follows from it.
    let init = stdout
        .lines()
        .find_map(|line| line.strip_prefix("initial: "))
        .map(parse)
        .expect("an initial line");
    assert_eq!(init, parse("!ack & !req | !ack & req"), "{stdout}");
    let pairs: Vec<_> = found.iter().map(|r| (&init, r)).collect();
    let proved = implications(&pairs, Semantics::Infinite, LIMITS).expect("the batch answers");
    for (repair, proved) in found.iter().zip(proved) {
        assert!(!proved, "{init} implies {repair}");
    }
    say(&format!("weaken on ack.smv:\n{stdout}"));

    let second = weaken(&model, ATOMS, PHI, 4, 30, 40);
    // Wall times vary between runs; everything else must not.
    let without_wall = |text: &str| -> String {
        text.lines()
            .filter(|l| !l.starts_with("wall:"))
            .map(|l| l.split(" time=").next().unwrap_or(l))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert_eq!(
        without_wall(&stdout),
        without_wall(&String::from_utf8_lossy(&second.stdout))
    );
}

#[test]
fn weaken_refuses_a_property_that_holds() {
    if !have(
        &["nuXmv", "ltlfilt"],
        "weaken_refuses_a_property_that_holds",
    ) {
        return;
    }
    let model = write_model("ack-holds.smv", MODEL);
    let output = weaken(&model, ATOMS, "G (req -> F ack)", 1, 1, 4);
    assert_eq!(output.status.code(), Some(1));
}

#[test]
fn search_bench_searches_a_degenerate_instance() {
    let test = "search_bench_searches_a_degenerate_instance";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    // x alternates from FALSE, so every run violates G p: M ⊨ ¬φ.
    let model = write_model(
        "toggle.smv",
        "MODULE main\nVAR x : boolean;\nASSIGN init(x) := FALSE; next(x) := !x;\nDEFINE p := x;\n",
    );
    let output = Command::new(env!("CARGO_BIN_EXE_search_bench"))
        .args(["--backend", "nuxmv", "--model"])
        .arg(&model)
        .args(["--atoms", "p", "--ltl", "G p", "--seed", "1"])
        .args(["--generations", "5", "--population", "8"])
        .args(["--status", "binary"])
        .output()
        .expect("run search_bench");
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    say(&stdout);
    assert!(stdout.contains("\"instance\":\"degenerate\""), "{stdout}");
    assert!(!stdout.contains("\"repairs\":[]"), "{stdout}");
    // Each repair carries its weakening flag, kept and share.
    let repairs = stdout.matches("\"formula\"").count();
    for key in ["\"weakening\":", "\"kept\":", "\"share\":"] {
        assert_eq!(stdout.matches(key).count(), repairs, "{key}: {stdout}");
    }
}

#[test]
fn search_bench_flags_or_filters_repairs_true_at_the_start() {
    let test = "search_bench_flags_or_filters_repairs_true_at_the_start";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let model = write_model(
        "toggle-initial.smv",
        "MODULE main\nVAR x : boolean;\nASSIGN init(x) := FALSE; next(x) := !x;\nDEFINE p := x;\n",
    );
    let run = |initial: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_search_bench"));
        command
            .args(["--backend", "nuxmv", "--model"])
            .arg(&model)
            .args(["--atoms", "p", "--ltl", "G p", "--seed", "1"])
            .args(["--generations", "5", "--population", "8"])
            .args(["--status", "binary"]);
        if let Some(initial) = initial {
            command.args(["--initial", initial]);
        }
        let output = command.output().expect("run search_bench");
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let ignored = run(Some("ignore"));
    assert!(!ignored.contains("\"initial"), "{ignored}");
    // The filter is the default.
    let default = run(None);
    assert!(default.contains("\"initial\":\"!p\""), "{default}");
    assert!(!default.contains("\"initial_trivial\":true"), "{default}");
    for mode in ["flag", "filter"] {
        let stdout = run(Some(mode));
        say(&stdout);
        assert!(stdout.contains("\"initial\":\"!p\""), "{stdout}");
        assert!(!stdout.contains("\"initial_trivial\":true") || mode == "flag");
        let repairs = stdout.matches("\"formula\"").count();
        assert_eq!(stdout.matches("\"initial_trivial\"").count(), repairs);
    }
}

/// DEFINEs naming the propositions of abp4 `p2false`, appended to its last
/// module, `main`.
const ABP4_DEFINES: &str = "
DEFINE
  s_get := sender.state = get;
  s_wait := sender.state = wait_for_ack;
  s_abp := sender.abp;
  r_ack0 := r2s_out.tag = ack0;
  r_ack1 := r2s_out.tag = ack1;
";
const ABP4_ATOMS: &str = "s_get,s_wait,s_abp,r_ack0,r_ack1";
/// `p2false.ltl` over those DEFINEs.
const ABP4_PHI: &str =
    "G (s_get -> X (!s_get U (s_wait & ((!s_abp & r_ack0) | (s_abp & r_ack1)))))";

#[test]
fn weaken_runs_on_lmcs_abp4_p2false() {
    let test = "weaken_runs_on_lmcs_abp4_p2false";
    if !have(&["nuXmv", "ltlfilt"], test) {
        return;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("bench/data/lmcs2006/fixed/abp4");
    let Ok(source) = std::fs::read_to_string(dir.join("abp4.smv")) else {
        say(&format!(
            "skipping {test}: no {} (link bench/data)",
            dir.display()
        ));
        return;
    };
    let original = std::fs::read_to_string(dir.join("p2false.ltl")).expect("read p2false.ltl");
    // The DEFINE spelling must say what the shipped property says.
    let respelled = ABP4_PHI
        .replace("s_get", "(sender.state=get)")
        .replace("s_wait", "(sender.state=wait_for_ack)")
        .replace("s_abp", "(sender.abp)")
        .replace("r_ack0", "(r2s_out.tag=ack0)")
        .replace("r_ack1", "(r2s_out.tag=ack1)");
    let squash = |s: &str| {
        s.chars()
            .filter(|c| !c.is_whitespace() && *c != '(' && *c != ')')
            .collect::<String>()
    };
    assert_eq!(squash(&respelled), squash(&original));

    let model = write_model("abp4-defines.smv", &(source + ABP4_DEFINES));
    let start = Instant::now();
    let output = weaken(&model, ABP4_ATOMS, ABP4_PHI, 1, 30, 40);
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(
        output.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let found = repairs(&stdout);
    confirm(&model, ABP4_ATOMS, &found);
    say(&format!(
        "weaken on abp4 p2false ({:.1}s, {} repairs, all confirmed):\n{stdout}",
        start.elapsed().as_secs_f64(),
        found.len()
    ));
    // s_get and s_wait are two values of sender.state, so the encoding
    // invariant makes the repair with both in its antecedent trivial.
    assert!(stdout.contains("exclusive: s_get, s_wait"), "{stdout}");
    let trivial = parse(
        "G (s_get & s_wait -> X (!s_get U (s_wait & ((!s_abp & r_ack0) | (s_abp & r_ack1)))))",
    );
    assert!(!found.contains(&trivial), "{stdout}");
    // Every repair carries a semantic score in [0, 1].
    for line in stdout.lines().filter_map(|l| l.strip_prefix("repair\t")) {
        let semantic: f64 = line.split('\t').nth(1).unwrap().parse().unwrap();
        assert!((0.0..=1.0).contains(&semantic), "{line}");
    }
    // The U weakened to X F, a repair of earlier runs, is vacuous in s_get:
    // M satisfies G X F (s_wait & ...), so it says nothing about s_get.
    let eventual = parse("G (s_get -> X F (s_wait & ((!s_abp & r_ack0) | (s_abp & r_ack1))))");
    let atoms: Vec<&str> = ABP4_ATOMS.split(',').collect();
    let backend = Nuxmv::new(&model, atoms.iter().copied(), LIMITS);
    let mut oracle = Oracle::new(backend, Words::sample(atoms.iter().copied(), 1), LIMITS);
    assert_eq!(oracle.check(&eventual), Verdict::Holds);
    let found = vacuity(&eventual, &mut oracle, &mut VacuityCounts::default());
    assert!(found.subformulae.contains(&parse("s_get")), "{found:?}");
}

/// The value of the count field `name` in a `search_bench` JSON line.
fn count(line: &str, name: &str) -> usize {
    let key = format!("\"{name}\":");
    let at = line
        .find(&key)
        .unwrap_or_else(|| panic!("no {name}: {line}"));
    let digits: String = line[at + key.len()..]
        .chars()
        .take_while(char::is_ascii_digit)
        .collect();
    digits.parse().expect("a count")
}

/// The text of the `n`th `repairs` array in a `search_bench` JSON line. A
/// climbed run writes its pre-climb one first.
fn repairs_text(line: &str, n: usize) -> &str {
    let rest = line.split("\"repairs\":[").nth(n + 1);
    let rest = rest.unwrap_or_else(|| panic!("no repairs {n}: {line}"));
    &rest[..rest.find(']').expect("the array ends")]
}

/// The repair formulas in a `search_bench` JSON line.
fn bench_repairs(line: &str) -> Vec<Formula> {
    let last = line.matches("\"repairs\":[").count() - 1;
    repairs_text(line, last)
        .split("{\"formula\":\"")
        .skip(1)
        .map(|rest| parse(rest.split('"').next().unwrap()))
        .collect()
}

#[test]
fn search_bench_random_mutation_finds_repairs_that_hold() {
    let test = "search_bench_random_mutation_finds_repairs_that_hold";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let model = write_model("ack-random.smv", MODEL);
    let run = |search: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_search_bench"))
            .args(["--backend", "nuxmv", "--model"])
            .arg(&model)
            .args(["--atoms", ATOMS, "--ltl", PHI, "--seed", "4"])
            .args(["--generations", "30", "--population", "40"])
            .args(["--status", "binary", "--search", search])
            .output()
            .expect("run search_bench");
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let first = run("random");
    say(&first);
    assert!(first.contains("\"search\":\"random\""), "{first}");
    let found = bench_repairs(&first);
    assert!(!found.is_empty(), "no repair: {first}");
    confirm(&model, ATOMS, &found);
    // The same seed gives the same repairs.
    assert_eq!(bench_repairs(&run("random")), found);
    // Both searches breed 1 + G × P candidates and score at most that.
    let genetic = run("ga");
    assert!(genetic.contains("\"search\":\"ga\""), "{genetic}");
    for line in [&first, &genetic] {
        assert_eq!(count(line, "bred"), 1 + 30 * 40, "{line}");
        assert!(count(line, "scored") <= 1 + 30 * 40, "{line}");
    }
}

#[test]
fn a_strictly_implied_holder_is_demoted() {
    if !have(&["ltlfilt"], "a_strictly_implied_holder_is_demoted") {
        return;
    }
    let atoms: Vec<std::sync::Arc<str>> = ["a", "b"].into_iter().map(Into::into).collect();
    let mut demoter = Demoter::new(&atoms, Semantics::Infinite, LIMITS);
    let phi = parse("G a");
    let pool = vec![
        scored("G a", true, &phi),
        // G a implies it.
        scored("F a", true, &phi),
        // Equivalent to G a, so neither demotes the other.
        scored("G G a", true, &phi),
        // Incomparable with the rest.
        scored("F b", true, &phi),
        // G a implies it, but it fails, so it is never compared.
        scored("a", false, &phi),
    ];
    assert_eq!(demoter.demoted(&pool), [false, true, false, false, false]);
    let asked = demoter.counts().pairs;
    assert!(asked >= 1);
    // The verdicts are memoised, so the next generation asks nothing new.
    demoter.demoted(&pool);
    assert_eq!(demoter.counts().pairs, asked);
    assert_eq!(demoter.counts().demoted, 2);
}

#[test]
fn demotion_compares_under_the_semantics_of_the_runs() {
    let test = "demotion_compares_under_the_semantics_of_the_runs";
    if !have(&["ltlfilt", "ltlf2dfa"], test) {
        return;
    }
    let atoms: Vec<std::sync::Arc<str>> = ["a", "b"].into_iter().map(Into::into).collect();
    let phi = parse("G F a");
    // On a finite word both G F a and F G a say that a holds at the end, so
    // the first implies the second. A lasso that alternates a refutes it.
    let pool = vec![
        scored("G F a", true, &phi),
        scored("(F G a) | b", true, &phi),
    ];
    for (semantics, demoted) in [(Semantics::Finite, true), (Semantics::Infinite, false)] {
        let mut demoter = Demoter::new(&atoms, semantics, LIMITS);
        assert_eq!(demoter.demoted(&pool), [false, demoted], "{semantics:?}");
    }
}

#[test]
fn the_climb_reaches_strict_proved_strengthenings() {
    let test = "the_climb_reaches_strict_proved_strengthenings";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let atoms = ["s_get", "s_send", "s_wait"];
    let mut oracle = oracle_on("cycle-climb.smv", CYCLE, &atoms);
    let invariant = invariant(&exclusive_groups(CYCLE));
    let phi = parse("G (s_get -> X (s_send & s_get))");
    let start = parse("G (s_get -> X F s_send)");
    let population = [scored("G (s_get -> X F s_send)", true, &phi)];
    let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let plain = gate(
        &phi,
        &population,
        &invariant,
        &mut oracle,
        &mut counter,
        LIMITS,
        LIMITS,
    );
    let plain: Vec<Formula> = plain.repairs.iter().map(|r| r.formula.clone()).collect();
    assert_eq!(plain, std::slice::from_ref(&start));
    for rules in [RuleSet::Peredur, RuleSet::Ordered] {
        let (outcome, counts) = gate_climbed(
            &phi,
            &population,
            &invariant,
            &mut oracle,
            &mut counter,
            rules,
            LIMITS,
            LIMITS,
        );
        say(&format!("{rules:?}: {counts:?} {:?}", outcome.repairs));
        assert!(outcome.errors.is_empty(), "{:?}", outcome.errors);
        assert!(counts.steps >= 1, "{counts:?}");
        let found: Vec<Formula> = outcome.repairs.iter().map(|r| r.formula.clone()).collect();
        assert!(!found.contains(&start), "{found:?}");
        let model = write_model("cycle-climb-check.smv", CYCLE);
        confirm(&model, &atoms.join(","), &found);
        // r is a weakening, so the rule asks φ ⇒ c, as before.
        let pairs: Vec<(&Formula, &Formula)> = found.iter().map(|r| (&phi, r)).collect();
        assert!(implied(&pairs).into_iter().all(|p| p), "{found:?}");
        let pairs: Vec<(&Formula, &Formula)> = found
            .iter()
            .flat_map(|r| [(r, &start), (&start, r)])
            .collect();
        let proved = implications(&pairs, Semantics::Infinite, LIMITS).expect("the batch answers");
        for (r, proved) in found.iter().zip(proved.chunks(2)) {
            assert_eq!(
                proved,
                [true, false],
                "{r} is not strictly stronger than {start}"
            );
        }
    }
}

/// `a` always holds, `b` and `c` alternate, `c` first, so φ = G (a & b)
/// fails and F c holds without φ implying it.
const ALTERNATE: &str = "MODULE main
VAR x : boolean;
ASSIGN init(x) := FALSE; next(x) := !x;
DEFINE a := TRUE; b := x; c := !x;
";

/// `a` never holds, and `b` and `c` alternate, `c` first.
const ALTERNATE_NO_A: &str = "MODULE main
VAR x : boolean;
ASSIGN init(x) := TRUE; next(x) := !x;
DEFINE a := FALSE; b := !x; c := x;
";

/// The climb from `start` under φ = G (a & b) on `model`, with the repairs
/// it reports and what it did.
fn climb_from(name: &str, model: &str, start: &str) -> (Vec<(Formula, bool)>, u64) {
    let phi = parse("G (a & b)");
    let mut oracle = oracle_on(name, model, &["a", "b", "c"]);
    let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let (outcome, counts) = gate_climbed(
        &phi,
        &[scored(start, true, &phi)],
        &Formula::tt(),
        &mut oracle,
        &mut counter,
        RuleSet::Peredur,
        LIMITS,
        LIMITS,
    );
    say(&format!("{name}: {counts:?} {:?}", outcome.repairs));
    assert!(outcome.errors.is_empty(), "{:?}", outcome.errors);
    let found = (outcome.repairs.iter())
        .map(|r| (r.formula.clone(), r.weakening))
        .collect();
    (found, counts.steps)
}

#[test]
fn the_climb_strengthens_a_repair_that_is_no_weakening_within_phi() {
    let test = "the_climb_strengthens_a_repair_that_is_no_weakening_within_phi";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let (phi, start) = (parse("G (a & b)"), parse("F c"));
    // φ does not imply F c, so every c that implies F c fails the old rule
    // φ ⇒ c. Some, such as F (c & a), still hold and keep φ ∧ c ≡ φ ∧ F c.
    assert_eq!(implied(&[(&phi, &start)]), [false]);
    let (found, steps) = climb_from("alternate.smv", ALTERNATE, "F c");
    assert!(steps >= 1, "{found:?}");
    // A top keeps the share of F c and is strictly stronger, so it
    // replaces F c in the output.
    assert!(found.iter().all(|(top, _)| *top != start), "{found:?}");
    let model = write_model("alternate-check.smv", ALTERNATE);
    let tops: Vec<Formula> = found.iter().map(|(f, _)| f.clone()).collect();
    confirm(&model, "a,b,c", &tops);
    let both = |f: &Formula| Formula::binary(BinaryOp::And, phi.clone(), f.clone());
    let phi_start = both(&start);
    for (top, weakening) in &found {
        assert!(!weakening, "{top} is a weakening");
        let phi_top = both(top);
        let pairs = [
            (top, &start),
            (&start, top),
            (&phi_top, &phi_start),
            (&phi_start, &phi_top),
            (&phi, top),
        ];
        assert_eq!(
            implied(&pairs),
            [true, false, true, true, false],
            "{top} against {start}"
        );
    }
}

#[test]
fn the_climb_rejects_a_step_that_drops_behaviour_of_phi() {
    let test = "the_climb_rejects_a_step_that_drops_behaviour_of_phi";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    // Every strengthening of F c that holds here, such as F c & !a or
    // F (c & !b), rejects runs that G (a & b) & F c allows.
    let (found, steps) = climb_from("alternate-no-a.smv", ALTERNATE_NO_A, "F c");
    assert_eq!(steps, 0, "{found:?}");
    assert_eq!(found, [(parse("F c"), false)]);
}

#[test]
fn search_bench_runs_the_order_arms() {
    let test = "search_bench_runs_the_order_arms";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let model = write_model("ack-order.smv", MODEL);
    let run = |extra: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_search_bench"))
            .args(["--backend", "nuxmv", "--model"])
            .arg(&model)
            .args(["--atoms", ATOMS, "--ltl", PHI, "--seed", "4"])
            .args(["--generations", "20", "--population", "30"])
            .args(["--status", "binary"])
            .args(extra)
            .output()
            .expect("run search_bench");
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let plain = run(&[]);
    for name in [
        "demoted",
        "demotion_pairs",
        "climb_steps",
        "climb_checked",
        "climb_pairs",
    ] {
        assert_eq!(count(&plain, name), 0, "{name}: {plain}");
    }
    let arms = run(&[
        "--monotone-direction",
        "gated",
        "--rules",
        "ordered",
        "--demotion",
        "on",
        "--climb",
        "on",
    ]);
    say(&arms);
    let found = bench_repairs(&arms);
    assert!(!found.is_empty(), "no repair: {arms}");
    confirm(&model, ATOMS, &found);
    assert!(count(&arms, "climb_checked") > 0, "{arms}");
    assert_eq!(
        bench_repairs(&run(&[
            "--monotone-direction",
            "gated",
            "--rules",
            "ordered",
            "--demotion",
            "on",
            "--climb",
            "on",
        ])),
        found
    );
}

#[test]
fn search_bench_runs_the_mutate_first_arm() {
    let test = "search_bench_runs_the_mutate_first_arm";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let model = write_model("ack-mutate-first.smv", MODEL);
    let run = |extra: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_search_bench"))
            .args(["--backend", "nuxmv", "--model"])
            .arg(&model)
            .args(["--atoms", ATOMS, "--ltl", PHI, "--seed", "4"])
            .args(["--generations", "20", "--population", "30"])
            .args(["--status", "binary", "--monotone-direction", "gated"])
            .args(extra)
            .output()
            .expect("run search_bench");
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let plain = run(&[]);
    assert!(plain.contains("\"mutate_first\":false"), "{plain}");
    let arm = run(&["--mutate-first", "on"]);
    say(&arm);
    assert!(arm.contains("\"mutate_first\":true"), "{arm}");
    assert_eq!(count(&arm, "bred"), count(&plain, "bred"));
    let found = bench_repairs(&arm);
    assert!(!found.is_empty(), "no repair: {arm}");
    confirm(&model, ATOMS, &found);
}

#[test]
fn a_climbed_run_records_the_run_without_the_climb() {
    let test = "a_climbed_run_records_the_run_without_the_climb";
    if !have(&["nuXmv", "ltlfilt", "ltl2tgba"], test) {
        return;
    }
    let model = write_model("ack-pre-climb.smv", MODEL);
    let mut steps = 0;
    for search in ["ga", "random"] {
        for seed in ["1", "2", "3"] {
            let run = |climb: &str| {
                let output = Command::new(env!("CARGO_BIN_EXE_search_bench"))
                    .args(["--backend", "nuxmv", "--model"])
                    .arg(&model)
                    .args(["--atoms", ATOMS, "--ltl", PHI, "--seed", seed])
                    .args(["--generations", "10", "--population", "20"])
                    .args(["--status", "binary", "--search", search, "--climb", climb])
                    .output()
                    .expect("run search_bench");
                assert!(output.status.success(), "{output:?}");
                String::from_utf8(output.stdout).unwrap()
            };
            let (plain, climbed) = (run("off"), run("on"));
            assert!(plain.contains("\"pre_climb\":null"), "{plain}");
            assert!(
                climbed.contains("\"pre_climb\":{\"repairs\":["),
                "{climbed}"
            );
            // Every field of every repair, in the same order.
            assert!(!repairs_text(&plain, 0).is_empty(), "{plain}");
            assert_eq!(repairs_text(&climbed, 0), repairs_text(&plain, 0));
            steps += count(&climbed, "climb_steps");
            // φ's generation and the ten bred, with a first holder in them.
            for line in [&plain, &climbed] {
                let times = line.split("\"generation_times\":[").nth(1).unwrap();
                assert_eq!(times.split(']').next().unwrap().split(',').count(), 11);
                assert!((1..=10).contains(&count(line, "first_holder_generation")));
            }
        }
    }
    assert!(
        steps > 0,
        "no run climbed, so the records were not told apart"
    );
}
