//! End-to-end tests of the exact solver: its tableau against Spot, and the
//! `exact` binary on a model of each kind of back end. Each test skips, with
//! a reason on stderr, when a tool it needs is not on `PATH` or its data is
//! absent.

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Arc;
use std::time::Duration;

use common::{have, Rng};
use gawain::exact::dag::{Dag, Ref};
use gawain::exact::implies::Implies;
use gawain::exact::tableau::{Answer, Goal, Tableau};
use gawain::ltl::{BinaryOp, Formula, UnaryOp};
use gawain::oracle::process::Limits;
use gawain::oracle::{implications, Semantics};

const LIMITS: Limits = Limits {
    timeout: Duration::from_secs(60),
    memory_bytes: 2 << 30,
};

fn random(rng: &mut Rng, size: usize) -> Formula {
    use BinaryOp::{And, Iff, Implies, Or, Release, Until, WeakUntil};
    use UnaryOp::{Eventually, Globally, Next, Not};
    if size <= 1 {
        return Formula::atom(["a", "b", "c"][rng.below(3)]);
    }
    if size == 2 || rng.below(3) == 0 {
        let op = [Not, Next, Eventually, Globally][rng.below(4)];
        return Formula::unary(op, random(rng, size - 1));
    }
    let op = [And, Iff, Implies, Or, Release, Until, WeakUntil][rng.below(7)];
    let left = 1 + rng.below(size - 2);
    Formula::binary(op, random(rng, left), random(rng, size - 1 - left))
}

/// The tableau and Spot agree on 600 random implications per semantics, and
/// each word the tableau returns refutes the implication.
#[test]
fn tableau_agrees_with_spot() {
    let atoms: Vec<Arc<str>> = ["a", "b", "c"].map(Arc::from).to_vec();
    for (semantics, tool) in [
        (Semantics::Infinite, "ltlfilt"),
        (Semantics::Finite, "ltlf2dfa"),
    ] {
        if !have(&[tool], "tableau_agrees_with_spot") {
            continue;
        }
        let mut rng = Rng(11);
        let pairs: Vec<(Formula, Formula)> = (0..600)
            .map(|i| {
                let size = 1 + rng.below(6);
                let a = random(&mut rng, size);
                let size = 1 + rng.below(6);
                let b = random(&mut rng, size);
                // Half the pairs hold or nearly hold, so both verdicts occur.
                match i % 4 {
                    0 => (Formula::binary(BinaryOp::And, a.clone(), b), a),
                    1 => (a.clone(), Formula::unary(UnaryOp::Eventually, a)),
                    _ => (a, b),
                }
            })
            .collect();
        let refs: Vec<_> = pairs.iter().map(|(a, b)| (a, b)).collect();
        let spot = implications(&refs, semantics, LIMITS).expect("a Spot batch");
        let mut tableau = Tableau::default();
        for ((a, b), holds) in pairs.iter().zip(&spot) {
            let mut dag = Dag::default();
            let goal: [Ref; 2] = [
                dag.add(a, &atoms).unwrap(),
                dag.add(b, &atoms).unwrap().flip(true),
            ];
            let answer = tableau.solve(&dag, Goal::All(&goal), semantics, atoms.len());
            assert_eq!(
                answer == Answer::Never,
                *holds,
                "{a} => {b} ({semantics:?})"
            );
            if let Answer::Word(word) = answer {
                assert!(goal.iter().all(|&r| word.satisfies(&dag, r)), "{a} => {b}");
            }
        }
        let held = spot.iter().filter(|&&h| h).count();
        assert!((150..450).contains(&held), "{held} of 600 hold");
    }
}

/// The repairs in the line `exact` prints for the instance `name` of `dir`,
/// whose status has to be `exact` and whose first repairs have to cost `cost`.
fn run(dir: &Path, name: &str, cost: usize) -> Vec<String> {
    let out = Command::new(env!("CARGO_BIN_EXE_exact"))
        .args(["--name", name, "--timeout", "60", "--dir"])
        .arg(dir)
        .output()
        .unwrap();
    let line = String::from_utf8(out.stdout).unwrap();
    let errors = String::from_utf8_lossy(&out.stderr);
    let want = format!("\"status\":\"exact\",\"cost\":{cost},");
    assert!(line.contains(&want), "{line}{errors}");
    (line.split("\"formula\":\"").skip(1))
        .map(|f| f.split('"').next().unwrap().to_string())
        .collect()
}

/// Runs `exact` on a fresh instance table with `model` as its only model.
fn exact(
    name: &str,
    backend: &str,
    model: &str,
    atoms: &str,
    phi: &str,
    cost: usize,
) -> Vec<String> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("exact")
        .join(name);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("model"), model).unwrap();
    let table = format!("name\tbackend\tmodel\tatoms\tphi\ni\t{backend}\tmodel\t{atoms}\t{phi}\n");
    fs::write(dir.join("instances.tsv"), table).unwrap();
    run(&dir, "i", cost)
}

/// Whether some formula of `found` implies `want`, by Spot.
fn some_implies(found: &[String], want: &str) -> bool {
    let want = want.parse().unwrap();
    let found: Vec<Formula> = found.iter().map(|f| f.parse().unwrap()).collect();
    let pairs: Vec<_> = found.iter().map(|f| (f, &want)).collect();
    let holds = implications(&pairs, Semantics::Infinite, LIMITS).expect("a Spot batch");
    holds.contains(&true)
}

/// x is false at the start and alternates. Of the formulas one move from
/// `G x`, the first letter settles `F !x`.
#[test]
fn exact_solves_a_nuxmv_model() {
    if !have(&["nuXmv", "ltlfilt"], "exact_solves_a_nuxmv_model") {
        return;
    }
    let model = "MODULE main\nVAR x : boolean;\nASSIGN init(x) := FALSE; next(x) := !x;\n";
    let found = exact("nuxmv", "nuxmv", model, "x", "G x", 1);
    assert_eq!(found, ["X x", "G F x"]);
}

/// The process leaves p after one step and stays away: `G p` should have
/// been about q.
#[test]
fn exact_solves_a_spin_model() {
    if !have(&["spin", "gcc", "ltlfilt"], "exact_solves_a_spin_model") {
        return;
    }
    let model = "byte s;\nbit a_p;\nbit a_q;\nactive proctype dve() {\n  d_step { s = 0; a_p = 1; a_q = 1 };\n  do\n  \
                 :: d_step { s < 2 -> s = s + 1; a_p = 0 }\n  :: d_step { s == 2 -> a_p = 0 }\n  od\n}\n\
                 #define p_p (a_p == 1)\n#define p_q (a_q == 1)\n";
    let found = exact("spin", "spin", model, "p_p,p_q", "G p_p", 1);
    assert!(found.contains(&"G p_q".to_string()), "{found:?}");
    assert!(!some_implies(&found, "X p_p"), "{found:?}");
}

/// φ has too many temporal nodes for the tableau, so Spot decides what it
/// implies. The trace breaks its last conjunct only.
#[test]
fn exact_asks_spot_about_a_large_formula() {
    if !have(&["ltlfilt"], "exact_asks_spot_about_a_large_formula") {
        return;
    }
    let chain = |atom: &str, n: usize| format!("{}{atom}", "X ".repeat(n));
    let all: Vec<String> = (1..18).map(|n| chain("a", n)).collect();
    let phi = format!("{} & G b", all.join(" & "));
    let trace = format!(
        "semantics infinite\natoms a b\n+ {}| 10\n",
        "11 ".repeat(20)
    );
    let found = exact("large", "traces", &trace, "a,b", &phi, 1);
    let kept = format!("{} & G a", all.join(" & ")).parse::<Formula>();
    assert!(found.contains(&kept.unwrap().to_string()), "{found:?}");
    assert!(!some_implies(&found, "G b"), "{found:?}");
}

/// A word for a question over some atoms of a group keeps the whole group
/// exclusive, so that it is a sound witness for other questions. The last
/// goal is too large for the tableau, so its word comes from Spot.
#[test]
fn a_word_keeps_groups_on_atoms_outside_the_question() {
    if !have(
        &["ltlfilt"],
        "a_word_keeps_groups_on_atoms_outside_the_question",
    ) {
        return;
    }
    let names: Vec<Arc<str>> = (0..20).map(|i| format!("p{i}").into()).collect();
    let mut implies = Implies::new(&names, Semantics::Infinite, vec![(0..20).collect()], LIMITS);
    let mut dag = Dag::default();
    let pairs: Vec<String> = (0..20)
        .flat_map(|i| (0..i).map(move |j| format!("(p{i} & p{j})")))
        .collect();
    let once: Formula = format!("G !({})", pairs.join(" | ")).parse().unwrap();
    let once = dag.add(&once, &names).unwrap();
    let wide: Vec<String> = (0..8).map(|i| format!("F p{i}")).collect();
    for text in ["G p0".to_string(), "p0 U p1".to_string(), wide.join(" & ")] {
        let goal = dag.add(&text.parse().unwrap(), &names).unwrap();
        let word = implies.word(&dag, &[goal]).unwrap().unwrap();
        assert!(word.satisfies(&dag, goal), "{text}");
        assert!(word.satisfies(&dag, once), "{text}: {word:?}");
    }
}

/// `move` takes a token from p to q; `back` takes two from q and puts two
/// on p. From p = 2 the only run is move, move, back, forever.
#[test]
fn exact_solves_a_petri_net() {
    if !have(&["verifypn", "ltlfilt"], "exact_solves_a_petri_net") {
        return;
    }
    let net = r#"<?xml version="1.0"?>
<pnml xmlns="http://www.pnml.org/version-2009/grammar/pnml">
 <net id="n" type="http://www.pnml.org/version-2009/grammar/ptnet"><page id="pg">
  <place id="p"><initialMarking><text>2</text></initialMarking></place>
  <place id="q"/>
  <transition id="move"/>
  <transition id="back"/>
  <arc id="a1" source="p" target="move"/>
  <arc id="a2" source="move" target="q"/>
  <arc id="a3" source="q" target="back"><inscription><text>2</text></inscription></arc>
  <arc id="a4" source="back" target="p"><inscription><text>2</text></inscription></arc>
 </page></net></pnml>"#;
    let properties = r#"<?xml version="1.0"?>
<property-set xmlns="http://mcc.lip6.fr/">
 <property><id>n-LTLFireability-00</id><description>every state can move</description>
  <formula><all-paths><globally>
   <is-fireable><transition>move</transition></is-fireable>
  </globally></all-paths></formula>
 </property>
</property-set>"#;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("exact/tapaal");
    fs::create_dir_all(dir.join("net")).unwrap();
    fs::write(dir.join("net/model.pnml"), net).unwrap();
    fs::write(dir.join("net/LTLFireability.xml"), properties).unwrap();
    let table = "name\tbackend\tmodel\tproperty\ni\ttapaal\tnet\tn-LTLFireability-00\n";
    fs::write(dir.join("instances.tsv"), table).unwrap();
    let found = run(&dir, "i", 1);
    assert!(found.contains(&"G F a0".to_string()), "{found:?}");
    assert!(!some_implies(&found, "X X a0"), "{found:?}");
}

/// A RERS 2016 property `G !a` that fails on its model.
#[test]
fn exact_solves_an_explicit_model() {
    if !have(&["ltl2tgba", "ltlfilt"], "exact_solves_an_explicit_model") {
        return;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("bench/data/eval");
    if !dir.join("instances.tsv").is_file() {
        eprintln!(
            "skipping exact_solves_an_explicit_model: {} is absent",
            dir.display()
        );
        return;
    }
    let found = run(&dir, "rers2016-103-p2", 1);
    assert!(!some_implies(&found, "G !p_c0_t2"), "{found:?}");
}
