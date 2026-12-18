//! The counter's automata: formulas in, one HOA automaton each out, from
//! `ltl2tgba -D` for lassos and `ltlf2dfa` for finite words.
//!
//! [`batch`] translates a whole generation in one exec, since start-up
//! dominates a short translation. One hard formula can hold the batch past
//! its time limit, and [`each`] then retries one formula per exec, several
//! at a time, so the hard one costs only itself. See "Parallel retries" in
//! `docs/dev/search.md`.

use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::ltl::Formula;
use crate::oracle::hoa::{self, Raw};
use crate::oracle::process::{self, Limits};
use crate::oracle::Semantics;

/// The execs that run at once in [`each`], as many as
/// [`crate::oracle::implications_each`] runs.
const RETRY_THREADS: usize = 4;

/// The automata of `formulas`, in order, from one exec. An `Err` covers the
/// whole batch: a timeout, a kill, or output that cannot be read.
pub fn batch(
    formulas: &[&Formula],
    semantics: Semantics,
    limits: Limits,
) -> Result<Vec<Raw>, String> {
    let mut input = String::new();
    for formula in formulas {
        let line = format!("{formula}\n");
        if line.matches('\n').count() != 1 {
            return Err(format!("cannot put {formula} on one line"));
        }
        input.push_str(&line);
    }
    let (tool, options) = match semantics {
        Semantics::Infinite => ("ltl2tgba", &["-D", "-H"][..]),
        Semantics::Finite => ("ltlf2dfa", &["-Ht"][..]),
    };
    let mut command = Command::new(tool);
    command.args(options).args(["-F", "-"]);
    let output = process::run(&mut command, &input, limits).map_err(|e| format!("{tool}: {e}"))?;
    if !output.status.success() {
        return Err(format!("{tool}: {}", output.stderr.trim()));
    }
    let automata = output
        .stdout
        .split_inclusive("--END--")
        .filter(|doc| doc.contains("--BODY--"))
        .map(hoa::parse_raw)
        .collect::<Result<Vec<_>, _>>()?;
    if automata.len() != formulas.len() {
        return Err(format!(
            "{tool}: {} automata for {} formulas",
            automata.len(),
            formulas.len()
        ));
    }
    Ok(automata)
}

/// The automaton of each of `formulas`, in order, from one exec per formula,
/// [`RETRY_THREADS`] at a time, each under the same `limits`.
pub fn each(
    formulas: &[&Formula],
    semantics: Semantics,
    limits: Limits,
) -> Vec<Result<Raw, String>> {
    let next = AtomicUsize::new(0);
    let mut found: Vec<(usize, Result<Raw, String>)> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..RETRY_THREADS.min(formulas.len()))
            .map(|_| {
                scope.spawn(|| {
                    let mut found = Vec::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(&formula) = formulas.get(i) else {
                            return found;
                        };
                        let automaton = batch(&[formula], semantics, limits);
                        found.push((i, automaton.map(|mut a| a.remove(0))));
                    }
                })
            })
            .collect();
        (workers.into_iter())
            .flat_map(|worker| worker.join().expect("a retry thread"))
            .collect()
    });
    found.sort_by_key(|&(i, _)| i);
    found.into_iter().map(|(_, automaton)| automaton).collect()
}
