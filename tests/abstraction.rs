//! End-to-end tests of the localisation abstraction with real Spot: on RERS
//! 2016 parallel problems 101 to 104 and 2018 problem 101, for every
//! property and a set of fixed-seed mutants, and for several kept sets (the
//! recorders of each property's atoms, random sets and all components),
//! every formula that holds on the abstraction holds on the concrete
//! structure, and the `Abstraction` back end gives exactly the verdicts of
//! `Explicit`.
//!
//! Each test skips, with a reason on stderr, when `ltl2tgba` is not on
//! `PATH` or the benchmark data is not unpacked under `bench/data/rers`.

use std::io::Write;
use std::path::Path;
use std::time::Duration;

use gawain::ltl::Formula;
use gawain::oracle::abstraction::{Abstraction, Policy};
use gawain::oracle::explicit::Explicit;
use gawain::oracle::process::Limits;
use gawain::oracle::{Backend, Verdict};
use gawain::rers::Model;

mod common;
use common::{have, mutant, properties, Rng};

const LIMITS: Limits = Limits {
    timeout: Duration::from_secs(60),
    memory_bytes: 2 << 30,
};

/// Mutants per property.
const MUTANTS: usize = 3;
/// Random kept sets per problem.
const RANDOM_SETS: usize = 3;

fn holds(verdict: &Verdict, what: &str) -> bool {
    match verdict {
        Verdict::Holds => true,
        Verdict::Fails(_) => false,
        Verdict::Unknown(reason) => panic!("{what}: {reason}"),
    }
}

/// Runs both checks on each problem file under `dir` (relative to
/// `bench/data/rers`), or prints why the test skips. Returns how many
/// (kept set, formula) pairs and back-end verdicts were compared.
fn agree(test: &str, dir: &str, problems: &[u32]) -> Option<(usize, usize)> {
    if !have(&["ltl2tgba"], test) {
        return None;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("bench/data/rers")
        .join(dir);
    if !dir.is_dir() {
        let _ = writeln!(
            std::io::stderr(),
            "skipping {test}: {} is absent",
            dir.display()
        );
        return None;
    }
    let (mut pairs, mut compared, mut proofs, mut refinements) = (0, 0, 0, 0);
    for &problem in problems {
        let path = dir.join(format!("problem{problem}/problem{problem}.pml"));
        let source = std::fs::read_to_string(&path).unwrap();
        let model = Model::parse(&source).unwrap();
        let concrete = model.explore().unwrap();
        let atoms: Vec<String> = concrete.atoms().iter().map(|a| a.to_string()).collect();
        let names: Vec<&str> = atoms.iter().map(String::as_str).collect();

        // Each property, followed by its mutants.
        let mut rng = Rng(problem as u64 + 7);
        let groups: Vec<Vec<Formula>> = (properties(&source).into_iter())
            .map(|(_, p)| {
                let mut group = vec![p.clone()];
                group.extend((0..MUTANTS).map(|_| mutant(&mut rng, &p, 2, &names)));
                group
            })
            .collect();
        let mut explicit = Explicit::new(concrete.clone(), LIMITS);
        let expected: Vec<Vec<Verdict>> = (groups.iter())
            .map(|g| g.iter().map(|f| explicit.check(f)).collect())
            .collect();

        // Abstract holds implies concrete holds, on each kept set.
        let n = model.component_count();
        let mut sets: Vec<Vec<bool>> = (groups.iter().step_by(10))
            .map(|g| model.recorders(g[0].atoms().iter().map(|a| &**a)))
            .collect();
        sets.extend((0..RANDOM_SETS).map(|_| (0..n).map(|_| rng.below(2) == 1).collect()));
        sets.push(vec![true; n]);
        for kept in &sets {
            let abstraction = model.explore_abstract(kept).unwrap();
            assert!(abstraction.state_count() >= 1);
            if !kept.contains(&false) {
                assert_eq!(abstraction.state_count(), concrete.state_count());
                assert_eq!(abstraction.transition_count(), concrete.transition_count());
            }
            let mut on_abstraction = Explicit::new(abstraction, LIMITS);
            for (group, verdicts) in groups.iter().zip(&expected) {
                for (f, verdict) in group.iter().zip(verdicts) {
                    let what = format!("{problem} {kept:?} {f}");
                    if holds(&on_abstraction.check(f), &what) {
                        assert!(holds(verdict, &what), "{what}: proved only on M̂");
                    }
                    pairs += 1;
                }
            }
        }

        // The back end's verdicts are Explicit's, lasso for lasso: one back
        // end per policy and property, started from its atoms, then one that
        // starts with every component chaos and checks every formula in turn.
        for policy in [
            Policy::Shared,
            Policy::Support,
            Policy::SupportRefined,
            Policy::Ladder,
        ] {
            for (group, verdicts) in groups.iter().zip(&expected) {
                let model = Model::parse(&source).unwrap();
                let atoms = group[0].atoms();
                let used = atoms.iter().map(|a| &**a);
                let mut backend = Abstraction::new(model, concrete.clone(), used, policy, LIMITS)
                    .unwrap()
                    .with_max_share(1.0);
                for (f, verdict) in group.iter().zip(verdicts) {
                    assert_eq!(&backend.check(f), verdict, "{problem} {policy:?} {f}");
                }
                let counts = backend.counts();
                proofs += counts.abstract_proofs;
                refinements += counts.refinements;
                compared += group.len();
            }
        }
        let model = Model::parse(&source).unwrap();
        let mut backend = Abstraction::keeping(model, concrete, vec![false; n], LIMITS)
            .unwrap()
            .with_max_share(1.0);
        for (group, verdicts) in groups.iter().zip(&expected) {
            for (f, verdict) in group.iter().zip(verdicts) {
                assert_eq!(&backend.check(f), verdict, "{problem} {f}");
            }
            compared += group.len();
        }
        proofs += backend.counts().abstract_proofs;
        refinements += backend.counts().refinements;
    }
    let _ = writeln!(
        std::io::stderr(),
        "{test}: {pairs} abstract checks sound, {compared} verdicts equal, \
         {proofs} abstract proofs, {refinements} refinements"
    );
    Some((pairs, compared))
}

#[test]
fn rers_2016_abstraction_keeps_the_verdicts() {
    let compared = agree(
        "rers_2016_abstraction_keeps_the_verdicts",
        "2016/ParallelRERS2016_version2/ParallelRERS2016_version2",
        &[101, 102, 103, 104],
    );
    assert!(compared.is_none_or(|(pairs, verdicts)| pairs > 0 && verdicts == 5 * 4 * 80));
}

/// 2018 problem 101 passes messages along chains of components.
#[test]
fn rers_2018_abstraction_keeps_the_verdicts() {
    let compared = agree(
        "rers_2018_abstraction_keeps_the_verdicts",
        "2018/ParallelLtlRers2018WithPml/ParallelLtlRers2018WithPml",
        &[101],
    );
    assert!(compared.is_none_or(|(pairs, verdicts)| pairs > 0 && verdicts == 5 * 4 * 20));
}
