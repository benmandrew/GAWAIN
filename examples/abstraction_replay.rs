//! Replays a logged stream of back-end queries through the explicit back
//! end and each abstraction policy, and times the products.
//!
//! Usage: `cargo run --release --example abstraction_replay -- MODEL.pml
//! 'φ' QUERIES [REPEATS]`. QUERIES is a file from `search_bench
//! --log-queries`, one formula per line. Each query's negation is
//! translated once, outside the timers, so the times cover only what the
//! policies change: the products with M and M̂ and the explorations of M̂.
//! Every policy must give the explicit back end's verdict on every query,
//! and the replay stops if one does not. Prints one JSON line per policy,
//! with the smallest total over REPEATS runs (default 3), after one line
//! for the explicit back end.

use std::time::{Duration, Instant};

use gawain::ltl::Formula;
use gawain::oracle::abstraction::{Abstraction, Policy};
use gawain::oracle::explicit::{negation, verdict};
use gawain::oracle::process::Limits;
use gawain::oracle::Verdict;
use gawain::rers::Model;

const LIMITS: Limits = Limits {
    timeout: Duration::from_secs(300),
    memory_bytes: 8 << 30,
};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [model_path, phi, queries, rest @ ..] = &args[..] else {
        panic!("usage: abstraction_replay MODEL.pml 'φ' QUERIES [REPEATS]");
    };
    let repeats: usize = rest.first().map_or(3, |r| r.parse().expect("REPEATS"));
    let source = std::fs::read_to_string(model_path).expect("the model");
    let phi: Formula = phi.parse().expect("φ");
    let started = Instant::now();
    let concrete = Model::parse(&source)
        .and_then(|m| m.explore())
        .expect("the model explores");
    let explore = started.elapsed();
    let formulas: Vec<Formula> = (std::fs::read_to_string(queries).expect("the queries"))
        .lines()
        .map(|l| l.parse().expect("a logged formula"))
        .collect();
    let started = Instant::now();
    let automata: Vec<_> = (formulas.iter())
        .map(|f| negation(f, LIMITS).expect("ltl2tgba"))
        .collect();
    let translate = started.elapsed();

    let mut best = Duration::MAX;
    let mut expected = Vec::new();
    let mut holds = 0;
    for _ in 0..repeats {
        let started = Instant::now();
        expected = automata.iter().map(|a| verdict(&concrete, a)).collect();
        best = best.min(started.elapsed());
        holds = (expected.iter()).filter(|v| **v == Verdict::Holds).count();
    }
    println!(
        "{{\"policy\":\"explicit\",\"queries\":{},\"holds\":{holds},\"states\":{},\
         \"explore\":{:.4},\"translate\":{:.4},\"product\":{:.4}}}",
        formulas.len(),
        concrete.state_count(),
        explore.as_secs_f64(),
        translate.as_secs_f64(),
        best.as_secs_f64()
    );

    let used = phi.atoms();
    for (name, policy) in [
        ("shared", Policy::Shared),
        ("support", Policy::Support),
        ("support-refined", Policy::SupportRefined),
        ("ladder", Policy::Ladder),
    ] {
        let mut best = Duration::MAX;
        let mut counts = None;
        for _ in 0..repeats {
            let model = Model::parse(&source).expect("the model");
            let copy = concrete.clone();
            let started = Instant::now();
            let mut backend =
                Abstraction::new(model, copy, used.iter().map(|a| &**a), policy, LIMITS)
                    .expect("the first abstraction explores");
            let mut total = started.elapsed();
            let started = Instant::now();
            for ((f, a), want) in formulas.iter().zip(&automata).zip(&expected) {
                let got = backend.decide(f, a);
                assert_eq!(&got, want, "{name} on {f}");
            }
            total += started.elapsed();
            best = best.min(total);
            counts = Some(backend.counts());
        }
        let n = counts.expect("at least one repeat");
        println!(
            "{{\"policy\":\"{name}\",\"product\":{:.4},\"abstract_time\":{:.4},\
             \"abstract_checks\":{},\"abstract_proofs\":{},\"refinements\":{},\
             \"abstractions\":{},\"abstract_states\":{},\"kept_components\":{}}}",
            best.as_secs_f64(),
            n.abstract_time.as_secs_f64(),
            n.abstract_checks,
            n.abstract_proofs,
            n.refinements,
            n.abstractions,
            n.abstract_states,
            n.kept_components
        );
    }
}
