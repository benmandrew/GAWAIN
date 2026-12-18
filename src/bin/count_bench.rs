//! Replays the counts of one search, for "Lasso count time" and "Parallel
//! retries" in `docs/dev/search.md`.
//!
//! ```text
//! count_bench [--timeout SECS] [--finite] DUMP
//! ```
//!
//! `DUMP` holds what one search asked its [`Counter`]: an optional `#`
//! comment line, φ, then each call's candidates one per line, each call
//! ended by a `---` line (`bench/notes/count-dump.patch` writes it). Each
//! call is replayed in order on one counter, as the search makes it, so
//! the cache hits are the same. `--finite` counts finite words under LTLf,
//! where the default counts lassos.
//!
//! Stdout gets one line per formula counted, `log2<TAB>formula`, with the
//! log2 count printed exactly (`None` for a failed count), so two builds can
//! be diffed. The formulas are φ, φ' and `φ & φ'` for each candidate, read
//! from [`Counter::log_counts`] after the replay, which counts any that
//! [`Counter::similarities`] skipped. Stderr gets one summary line for the
//! replay alone: the calls, the formulas, the failures, the execs, the wall
//! time of the counts and the part spent waiting on the tools. `--timeout`
//! bounds each translation exec (default 2 s, as in the search).

use std::collections::HashSet;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use gawain::count::Counter;
use gawain::ltl::{BinaryOp, Formula};
use gawain::oracle::process::Limits;
use gawain::oracle::Semantics;

const USAGE: &str = "usage: count_bench [--timeout SECS] [--finite] DUMP";

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("count_bench: {e}\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<(), String> {
    let mut timeout = 2;
    let mut semantics = Semantics::Infinite;
    let mut path = None;
    let mut given = std::env::args().skip(1);
    while let Some(arg) = given.next() {
        match arg.as_str() {
            "--timeout" => {
                let value = given.next().ok_or("--timeout needs a value")?;
                timeout = value.parse().map_err(|e| format!("--timeout: {e}"))?;
            }
            "--finite" => semantics = Semantics::Finite,
            _ if path.is_none() => path = Some(arg),
            _ => return Err(format!("unexpected argument {arg}")),
        }
    }
    let path = path.ok_or("no dump given")?;
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
    let parse = |line: &str| {
        line.parse::<Formula>()
            .map_err(|e| format!("{line:?}: {e}"))
    };
    let mut lines = text.lines().filter(|l| !l.starts_with('#'));
    let phi = parse(lines.next().ok_or("empty dump")?)?.canonical();
    let mut calls: Vec<Vec<Formula>> = vec![Vec::new()];
    for line in lines {
        if line == "---" {
            calls.push(Vec::new());
        } else {
            calls.last_mut().expect("one call").push(parse(line)?);
        }
    }
    calls.retain(|call| !call.is_empty());
    let limits = Limits {
        timeout: Duration::from_secs(timeout),
        memory_bytes: 4 << 30,
    };
    let mut counter = Counter::new(&phi, semantics, limits);
    let mut counted: Vec<Formula> = Vec::new();
    let mut seen = HashSet::new();
    let mut time = Duration::ZERO;
    for call in &calls {
        for candidate in call.iter().map(Formula::canonical) {
            let shared = Formula::binary(BinaryOp::And, phi.clone(), candidate.clone()).canonical();
            for formula in [phi.clone(), candidate, shared] {
                if seen.insert(formula.clone()) {
                    counted.push(formula);
                }
            }
        }
        let start = Instant::now();
        counter.similarities(call);
        time += start.elapsed();
    }
    let k = counter.counts();
    let logs = counter.log_counts(&counted);
    for (formula, log) in counted.iter().zip(logs) {
        println!("{log:?}\t{formula}");
    }
    eprintln!(
        "{path}: {} calls, {} formulas, {} failures, {} skipped, {} products, {} execs, count {:.3} s, tools {:.3} s",
        calls.len(),
        counted.len(),
        k.failures,
        k.skipped,
        k.products,
        k.translations,
        time.as_secs_f64(),
        k.tool_time.as_secs_f64()
    );
    Ok(())
}
