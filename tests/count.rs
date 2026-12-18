//! End-to-end tests of the model-counting similarity: `ltl2tgba` builds the
//! automata (`ltlf2dfa` under LTLf), and Ganak counts the labels too wide
//! for a truth table. Each expected score comes from a closed-form count of
//! the lassos (u, v) with |u| + |v| = [`BOUND`] whose word u v^ω is in the
//! language, or of the finite words of length 1 to [`BOUND`].
//!
//! Each test skips, with a reason on stderr, when a tool is not on `PATH`.

mod common;

use std::time::Duration;

use common::{have, parse};
use gawain::count::{similarity_from_logs, Counter, Drift, Objectives, Side, BOUND};
use gawain::ltl::{BinaryOp, Formula, UnaryOp};
use gawain::oracle::process::Limits;
use gawain::oracle::{implications, Semantics};
use gawain::search::{monotone_rewrite, Direction, Rng, RuleSet};

const LIMITS: Limits = Limits {
    timeout: Duration::from_secs(60),
    memory_bytes: 4 << 30,
};

/// log2 of k times `per_split`, the log2 count of each of the k splits.
fn splits(per_split: f64) -> f64 {
    per_split + (BOUND as f64).log2()
}

#[test]
fn counts_match_closed_forms_over_a_truth_table() {
    if !have(
        &["ltl2tgba"],
        "counts_match_closed_forms_over_a_truth_table",
    ) {
        return;
    }
    // Over two atoms, each split of G a has the 2^k lassos with a in
    // every letter, G a | G b has 2^(k+1) - 1, and G a implies G a | G b,
    // so it is the shared count. F a | F b misses only the one lasso with
    // neither atom anywhere, so it has 4^k - 1.
    let k = BOUND as i32;
    let phi = parse("G a");
    let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let found = counter.similarities(&[parse("G a | G b"), phi.clone(), parse("F a | F b")]);
    let ga = splits(k as f64);
    let either = splits((2f64.powi(k + 1) - 1.0).log2());
    let expected = similarity_from_logs(ga, either, ga);
    assert!((found[0] - expected).abs() < 1e-9, "{found:?} {expected}");
    assert!(found[0] < 1.0);
    assert_eq!(found[1], 1.0);
    let some = splits((4f64.powi(k) - 1.0).log2());
    let expected = similarity_from_logs(ga, some, ga);
    assert!((found[2] - expected).abs() < 1e-9, "{found:?} {expected}");
    let counts = counter.counts();
    assert_eq!((counts.translations, counts.formulas), (1, 5));
    assert_eq!((counts.ganak_calls, counts.failures), (0, 0));
    // Asked again, it is a cache hit with no exec.
    let again = counter.similarities(&[parse("G b | G a")]);
    assert_eq!(again, [found[0]]);
    assert_eq!(counter.counts().translations, 1);
}

#[test]
fn ganak_counts_a_label_wider_than_the_truth_table() {
    if !have(
        &["ltl2tgba", "ganak"],
        "ganak_counts_a_label_wider_than_the_truth_table",
    ) {
        return;
    }
    // φ = a0 & … & a20 over 21 atoms: its label mentions all 21, past the
    // truth table's 20. φ fixes the first letter, so each split has
    // 2^(21 (k-1)) lassos, and the candidate a0 & … & a19, which φ
    // implies, has twice as many.
    let all = |n: usize| -> Formula {
        let body = (0..n)
            .map(|i| format!("a{i}"))
            .collect::<Vec<_>>()
            .join(" & ");
        parse(&body)
    };
    let phi = all(21);
    let mut counter = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let found = counter.similarities(&[all(20)]);
    let narrow = splits(21.0 * (BOUND as f64 - 1.0));
    let expected = similarity_from_logs(narrow, narrow + 1.0, narrow);
    let counts = counter.counts();
    assert_eq!(counts.failures, 0, "{counts:?}");
    assert!(counts.ganak_calls >= 1, "{counts:?}");
    assert!((found[0] - expected).abs() < 1e-9, "{found:?} {expected}");
}

#[test]
fn equivalent_formulas_score_one() {
    if !have(&["ltl2tgba"], "equivalent_formulas_score_one") {
        return;
    }
    for (phi, same) in [
        ("a U b", "b | a & X (a U b)"),
        ("G a", "a & X G a"),
        ("F G a", "F G a & G F a"),
        ("a W b", "a U b | G a"),
        ("G (a -> F b)", "G (!a | F b) & G F (b | !a)"),
    ] {
        let mut counter = Counter::new(&parse(phi), Semantics::Infinite, LIMITS);
        let found = counter.similarities(&[parse(same)]);
        assert!(
            (found[0] - 1.0).abs() < 1e-9,
            "{phi} against {same}: {found:?}"
        );
    }
}

#[test]
fn liveness_weakenings_score_between_phi_and_top() {
    if !have(
        &["ltl2tgba"],
        "liveness_weakenings_score_between_phi_and_top",
    ) {
        return;
    }
    // On ack.smv, G(req -> F ack) weakens φ to liveness, and G F req ->
    // G F ack weakens it further. A finite prefix cannot tell either from ⊤,
    // but a lasso can.
    let mut counter = Counter::new(&parse("G (req -> X ack)"), Semantics::Infinite, LIMITS);
    let found = counter.similarities(&[
        parse("G (req -> F ack)"),
        parse("G F req -> G F ack"),
        Formula::tt(),
    ]);
    assert!(1.0 > found[0], "{found:?}");
    assert!(found[0] > found[1], "{found:?}");
    assert!(found[1] > found[2], "{found:?}");
}

#[test]
fn drift_is_zero_on_weakenings_and_one_when_phi_is_lost() {
    if !have(
        &["ltl2tgba", "ltlf2dfa"],
        "drift_is_zero_on_weakenings_and_one_when_phi_is_lost",
    ) {
        return;
    }
    // φ = G a. Every lasso of G a starts with a, so !a rejects all of
    // them, while the weakenings a and G F a reject none.
    let candidates = [parse("a"), parse("G F a"), parse("!a")];
    for semantics in [Semantics::Infinite, Semantics::Finite] {
        let mut counter = Counter::new(&parse("G a"), semantics, LIMITS);
        let rejections = counter.rejections(&candidates);
        let drifts: Vec<Drift> = counter.drifts(&candidates).into_iter().flatten().collect();
        assert_eq!(drifts.len(), 3, "{semantics:?}: a count failed");
        for (d, r) in drifts.iter().zip(&rejections).take(2) {
            assert_eq!((d.drift, d.share), (0.0, 0.0), "{semantics:?}");
            assert!(
                (d.kept - r).abs() < 1e-12,
                "{semantics:?}: {d:?} against {r}"
            );
        }
        assert_eq!(
            (drifts[2].drift, drifts[2].share),
            (1.0, 1.0),
            "{semantics:?}"
        );
        assert!(
            0.0 < drifts[2].kept && drifts[2].kept < 1.0,
            "{semantics:?}: {:?}",
            drifts[2]
        );
    }
}

#[test]
fn rejections_match_closed_forms_over_one_atom() {
    if !have(
        &["ltl2tgba", "ltlf2dfa"],
        "rejections_match_closed_forms_over_one_atom",
    ) {
        return;
    }
    // φ = G a over the one atom a. Under LTL each split has 2^k lassos, of
    // which ¬G a has all but one and ¬a the 2^(k-1) that start with !a.
    // ¬G F a = F G !a needs a loop of !a only, so a split with |v| = j has
    // 2^(k-j) lassos, 2^k - 1 in all.
    let k = BOUND as i32;
    let candidates = [Formula::tt(), parse("G a"), parse("a"), parse("G F a")];
    let mut counter = Counter::new(&parse("G a"), Semantics::Infinite, LIMITS);
    let found = counter.rejections(&candidates);
    let not_phi = splits((2f64.powi(k) - 1.0).log2());
    let expected = [
        0.0,
        1.0,
        splits((k - 1) as f64) / not_phi,
        (2f64.powi(k) - 1.0).log2() / not_phi,
    ];
    for ((candidate, found), expected) in candidates.iter().zip(found).zip(expected) {
        assert!(
            (found - expected).abs() < 1e-12,
            "{candidate}: {found} against {expected}"
        );
    }
    // Under LTLf, of the 2^n words of length n, ¬G a has all but one and
    // ¬a half.
    let sum = |term: &dyn Fn(i32) -> f64| (1..=k).map(term).sum::<f64>().log2();
    let mut counter = Counter::new(&parse("G a"), Semantics::Finite, LIMITS);
    let found = counter.rejections(&[Formula::tt(), parse("a")]);
    let expected = sum(&|n| 2f64.powi(n - 1)) / sum(&|n| 2f64.powi(n) - 1.0);
    assert_eq!(found[0], 0.0);
    assert!((found[1] - expected).abs() < 1e-12, "{found:?} {expected}");
}

#[test]
fn strength_side_matches_closed_forms_and_follows_implication() {
    if !have(
        &["ltl2tgba", "ltlf2dfa"],
        "strength_side_matches_closed_forms_and_follows_implication",
    ) {
        return;
    }
    // φ = G a over the one atom a, with the counts of
    // `rejections_match_closed_forms_over_one_atom`; ⊤ has 2^k lassos per
    // split. φ is counted like any candidate rather than scoring 1, and
    // G a ⇒ a ⇒ F a ⇒ ⊤ and G a ⇒ G F a ⇒ ⊤ order the scores.
    let k = BOUND as i32;
    let all = splits(k as f64);
    let candidates = [
        Formula::tt(),
        parse("G a"),
        parse("a"),
        parse("G F a"),
        parse("F a"),
        Formula::ff(),
    ];
    let mut counter =
        Counter::new(&parse("G a"), Semantics::Infinite, LIMITS).with_side(Side::Strength);
    let found = counter.similarities(&candidates);
    let expected = [
        0.0,
        splits((2f64.powi(k) - 1.0).log2()) / all,
        splits((k - 1) as f64) / all,
        (2f64.powi(k) - 1.0).log2() / all,
    ];
    for ((candidate, found), expected) in candidates.iter().zip(&found).zip(expected) {
        assert!(
            (found - expected).abs() < 1e-12,
            "{candidate}: {found} against {expected}"
        );
    }
    assert_eq!(found[5], 1.0, "⊥ rejects every lasso");
    assert!(found[1] > found[2] && found[2] > found[4] && found[4] > found[0]);
    assert!(found[1] > found[3] && found[3] > found[0]);
    // Under LTLf, of the 2^n words of length n, ¬G a has all but one and
    // ¬a half.
    let sum = |term: &dyn Fn(i32) -> f64| (1..=k).map(term).sum::<f64>().log2();
    let mut counter =
        Counter::new(&parse("G a"), Semantics::Finite, LIMITS).with_side(Side::Strength);
    let found = counter.similarities(&[Formula::tt(), parse("G a"), parse("a")]);
    let all = sum(&|n| 2f64.powi(n));
    let expected = [
        0.0,
        sum(&|n| 2f64.powi(n) - 1.0) / all,
        sum(&|n| 2f64.powi(n - 1)) / all,
    ];
    for (found, expected) in found.iter().zip(expected) {
        assert!(
            (found - expected).abs() < 1e-12,
            "{found} against {expected}"
        );
    }
}

#[test]
fn the_axes_are_strength_and_one_minus_the_share() {
    if !have(
        &["ltl2tgba"],
        "the_axes_are_strength_and_one_minus_the_share",
    ) {
        return;
    }
    // Under the axes, ⊤ rejects nothing and drops nothing of φ, and φ drops
    // nothing of itself. G a implies φ = F a, so it is stronger, and it
    // drops the lassos of F a that leave a somewhere.
    let phi = parse("F a");
    let candidates = [Formula::tt(), phi.clone(), parse("G a"), parse("G F a")];
    let mut axes =
        Counter::new(&phi, Semantics::Infinite, LIMITS).with_objectives(Objectives::Axes);
    let found = axes.objectives(&candidates);
    let mut strength = Counter::new(&phi, Semantics::Infinite, LIMITS).with_side(Side::Strength);
    let strengths = strength.similarities(&candidates);
    let shares: Vec<f64> = (axes.drifts(&candidates).into_iter())
        .map(|d| d.unwrap().share)
        .collect();
    for (i, objectives) in found.iter().enumerate() {
        assert_eq!(objectives.len(), 2, "{objectives:?}");
        assert_eq!(objectives[0], strengths[i], "{}", candidates[i]);
        assert_eq!(objectives[1], 1.0 - shares[i], "{}", candidates[i]);
    }
    assert_eq!(found[0], [0.0, 1.0], "⊤");
    assert_eq!(found[1][1], 1.0, "φ");
    assert!(found[1][0] > 0.0, "{found:?}");
    assert!(found[2][0] > found[1][0] && found[2][1] < 1.0, "{found:?}");
    assert!(found[3][0] > found[1][0] && found[3][1] < 1.0, "{found:?}");
    // The default objectives are the similarity alone.
    let mut semantic = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let similarities = Counter::new(&phi, Semantics::Infinite, LIMITS).similarities(&candidates);
    let wrapped: Vec<Vec<f64>> = similarities.into_iter().map(|s| vec![s]).collect();
    assert_eq!(semantic.objectives(&candidates), wrapped);
}

#[test]
fn rejected_side_follows_rejections_on_weakenings_and_separates_near_top() {
    if !have(
        &["ltl2tgba"],
        "rejected_side_follows_rejections_on_weakenings_and_separates_near_top",
    ) {
        return;
    }
    // On BEEM anderson, φ accepts about 96% of lassos, and the accepted-side
    // similarity puts this weakening within 1e-11 of ⊤.
    let phi = parse("G (w -> F c)");
    let weakening = parse("c W F (w -> F c & !c)");
    let candidates = [Formula::tt(), weakening, phi.clone()];
    let mut accepted = Counter::new(&phi, Semantics::Infinite, LIMITS);
    let near = accepted.similarities(&candidates);
    assert!((near[1] - near[0]).abs() < 1e-6, "{near:?}");
    let mut rejected = Counter::new(&phi, Semantics::Infinite, LIMITS).with_side(Side::Rejected);
    let found = rejected.similarities(&candidates);
    let strength = rejected.rejections(&candidates);
    assert_eq!(found[0], 0.0, "⊤ rejects nothing");
    assert_eq!(found[2], 1.0);
    // For a weakening, ¬φ' is the shared count, so the harmonic mean is
    // 2r / (1 + r) for the rejection strength r.
    let r = strength[1];
    assert!(
        (found[1] - 2.0 * r / (1.0 + r)).abs() < 1e-12,
        "{found:?} {strength:?}"
    );
    assert!(found[1] > 0.1, "{found:?}");
    // A strengthening rejects more than φ and is penalised, where the
    // rejection strength alone would clamp it to 1.
    let stronger = rejected.similarities(&[parse("G (w -> c)"), Formula::ff()]);
    assert!(stronger.iter().all(|&s| s < 1.0), "{stronger:?}");
}

/// 1,200 pairs (ψ, χ) with ψ ⇒ χ, from the monotone rewrite of random
/// depth-4 formulas over three atoms, as in `tests/search.rs`. Each
/// implication holds under LTL, as Spot must prove. Under LTLf the rewrites
/// are not all monotone (weak `X a` does not imply `F a`), so only the
/// pairs Spot proves under `semantics` are kept.
fn implied_pairs(semantics: Semantics) -> Vec<(Formula, Formula)> {
    let names = ["a", "b", "c"];
    let atoms: Vec<std::sync::Arc<str>> = names.iter().map(|&n| n.into()).collect();
    let mut gen = common::Rng(0x005E_ED0F_0DD5);
    let mut rng = Rng::new(17);
    let mut pairs = Vec::new();
    for i in 0..1200 {
        let subject = common::formula(&mut gen, 4, &names);
        if i % 2 == 0 {
            let child = monotone_rewrite(
                &subject,
                Direction::Weaken,
                &atoms,
                RuleSet::Peredur,
                &mut rng,
            );
            pairs.push((subject, child));
        } else {
            let child = monotone_rewrite(
                &subject,
                Direction::Strengthen,
                &atoms,
                RuleSet::Peredur,
                &mut rng,
            );
            pairs.push((child, subject));
        }
    }
    let refs: Vec<_> = pairs.iter().map(|(p, q)| (p, q)).collect();
    let proved = implications(&refs, Semantics::Infinite, LIMITS).expect("the batch answers");
    assert!(proved.iter().all(|&p| p), "a rewrite moved the wrong way");
    let proved = implications(&refs, semantics, LIMITS).expect("the batch answers");
    pairs
        .into_iter()
        .zip(proved)
        .filter(|&(_, proved)| proved)
        .map(|(pair, _)| pair)
        .collect()
}

#[test]
fn counts_are_monotone_under_implication() {
    let test = "counts_are_monotone_under_implication";
    if have(&["ltl2tgba", "ltlfilt"], test) {
        // ⊤ counts every lasso.
        let every = 3.0 * BOUND as f64 + (BOUND as f64).log2();
        assert_monotone(test, Semantics::Infinite, every);
    }
}

#[test]
fn finite_counts_are_monotone_under_ltlf_implication() {
    let test = "finite_counts_are_monotone_under_ltlf_implication";
    if have(&["ltlf2dfa", "ltlfilt"], test) {
        // ⊤ counts every word of length 1 to k over three atoms.
        let every = (1..=BOUND as i32).map(|n| 8f64.powi(n)).sum::<f64>().log2();
        assert_monotone(test, Semantics::Finite, every);
    }
}

/// Counts both sides of every implied pair under `semantics` and checks
/// that none exceeds its consequence, or `every`, the count of ⊤.
fn assert_monotone(test: &str, semantics: Semantics, every: f64) {
    let pairs = implied_pairs(semantics);
    // φ fixes the universe at the three atoms.
    let mut counter = Counter::new(&parse("a & b & c"), semantics, LIMITS);
    // Each pair, then each pair negated and swapped, since ψ ⇒ χ is
    // ¬χ ⇒ ¬ψ: the counts of the rejection strength.
    let not = |f: &Formula| Formula::unary(UnaryOp::Not, f.clone());
    let formulas: Vec<Formula> = pairs
        .iter()
        .flat_map(|(p, q)| [p.clone(), q.clone()])
        .chain(pairs.iter().flat_map(|(p, q)| [not(q), not(p)]))
        .chain([Formula::tt()])
        .collect();
    let start = std::time::Instant::now();
    let logs = counter.log_counts(&formulas);
    eprintln!(
        "{test}: {} counts in {:.2?}",
        formulas.len(),
        start.elapsed()
    );
    assert!(logs.iter().all(Option::is_some), "a count failed");
    let logs: Vec<f64> = logs.into_iter().map(Option::unwrap).collect();
    let (top, logs) = logs.split_last().unwrap();
    let top = *top;
    assert!((top - every).abs() < 1e-9, "⊤ counts {top}, not {every}");
    let above_top = logs.iter().filter(|&&l| l > top + 1e-9).count();
    let (positive, negated) = logs.split_at(2 * pairs.len());
    for (logs, what) in [
        (positive, "count(ψ) > count(χ)"),
        (negated, "count(¬χ) > count(¬ψ)"),
    ] {
        let violations: Vec<_> = pairs
            .iter()
            .zip(logs.chunks(2))
            .filter(|(_, l)| l[0] > l[1] + 1e-9)
            .collect();
        let strict = logs.chunks(2).filter(|l| l[0] < l[1] - 1e-9).count();
        eprintln!(
            "{test}: {} of {} pairs have {what}; {strict} pairs strictly ordered",
            violations.len(),
            pairs.len()
        );
        for ((p, q), l) in violations.iter().take(5) {
            eprintln!("  {p}  =>  {q}: {:.12} > {:.12}", l[0], l[1]);
        }
        assert!(violations.is_empty());
    }
    eprintln!("{test}: {above_top} counts exceed ⊤");
    assert_eq!(above_top, 0);
}

#[test]
fn finite_counts_match_closed_forms_and_differ_from_lasso_counts() {
    if !have(
        &["ltlf2dfa", "ltl2tgba"],
        "finite_counts_match_closed_forms",
    ) {
        return;
    }
    // Over the one atom a, with n the word length from 1 to k: every word
    // gives 2^n per length, a gives 2^(n-1), G a one word, F a all but one,
    // weak X a every word of length 1 and half the longer ones, strong
    // X[!] true every word but those of length 1, and weak X false only
    // those of length 1.
    let k = BOUND as i32;
    let pow = |n: i32| 2f64.powi(n);
    let sum = |from: i32, term: &dyn Fn(i32) -> f64| (from..=k).map(term).sum::<f64>().log2();
    let cases: [(&str, f64); 7] = [
        ("a | !a", sum(1, &|n| pow(n))),
        ("a", sum(1, &|n| pow(n - 1))),
        ("G a", (k as f64).log2()),
        ("F a", sum(1, &|n| pow(n) - 1.0)),
        (
            "X a",
            (2.0 + (2..=k).map(|n| pow(n - 1)).sum::<f64>()).log2(),
        ),
        ("X[!] (a | !a)", sum(2, &|n| pow(n))),
        ("X false", 1.0),
    ];
    let mut counter = Counter::new(&parse("a"), Semantics::Finite, LIMITS);
    let formulas: Vec<Formula> = cases.iter().map(|(f, _)| parse(f)).collect();
    let found = counter.log_counts(&formulas);
    for ((text, expected), found) in cases.iter().zip(&found) {
        let found = found.unwrap_or_else(|| panic!("no count for {text}"));
        assert!(
            (found - expected).abs() < 1e-9,
            "{text}: {found} against {expected}"
        );
    }
    // Under LTL, X[!] true is true, so the lasso count cannot tell them
    // apart, and weak X false is false.
    let mut lassos = Counter::new(&parse("a"), Semantics::Infinite, LIMITS);
    let infinite = lassos.log_counts(&[
        formulas[0].clone(),
        formulas[5].clone(),
        formulas[6].clone(),
    ]);
    assert_eq!(infinite[0], infinite[1]);
    assert_eq!(infinite[2], Some(f64::NEG_INFINITY));
}

#[test]
fn a_failed_batch_is_retried_and_a_failed_operand_spares_its_conjunction() {
    let test = "a_failed_batch_is_retried_and_a_failed_operand_spares_its_conjunction";
    if !have(&["ltlf2dfa"], test) {
        return;
    }
    // The automaton of F (a & X^30 b) tracks which of the last 30 letters
    // held a, so it has 2^30 states and no limit here lets it finish.
    let hard = format!("F (a & {}b)", "X ".repeat(30));
    let candidates = [parse("a"), parse(&hard), parse("F a"), parse("a | b")];
    let phi = parse("G a & F b");
    let limits = Limits {
        timeout: Duration::from_secs(2),
        memory_bytes: 1 << 30,
    };
    let mut counter = Counter::new(&phi, Semantics::Finite, limits);
    let found = counter.similarities(&candidates);
    assert_eq!(found[1], 0.0);
    // The hard candidate fails alone, and its conjunction is not tried.
    let counts = counter.counts();
    assert_eq!((counts.failures, counts.skipped), (1, 1), "{counts:?}");
    let easy = [parse("a"), parse("F a"), parse("a | b")];
    let expected = Counter::new(&phi, Semantics::Finite, limits).similarities(&easy);
    assert_eq!([found[0], found[2], found[3]], expected[..]);
    assert!(expected.iter().all(|&s| s > 0.0), "{expected:?}");
}

#[test]
fn products_count_conjunctions_as_their_translations_do() {
    let test = "products_count_conjunctions_as_their_translations_do";
    if !have(&["ltlf2dfa"], test) {
        return;
    }
    // Random pairs, and a φ with an atom the candidates lack. The first
    // counter scores the candidates, so it counts φ & φ' on a product; the
    // second is asked for φ & φ' alone, so it translates it.
    let names = ["a", "b", "c"];
    let mut gen = common::Rng(0x0BAD_CAFE);
    let mut accepting = 0;
    for _ in 0..20 {
        let phi = Formula::binary(
            BinaryOp::Or,
            common::formula(&mut gen, 4, &names),
            parse("G d"),
        )
        .canonical();
        let candidates: Vec<Formula> = (0..30)
            .map(|_| common::formula(&mut gen, 4, &names).canonical())
            .collect();
        let not = |f: &Formula| Formula::unary(UnaryOp::Not, f.clone());
        let and = |f: &Formula| Formula::binary(BinaryOp::And, phi.clone(), f.clone()).canonical();
        let shared: Vec<Formula> = (candidates.iter())
            .flat_map(|c| [and(c), and(&not(c))])
            .collect();
        let mut products = Counter::new(&phi, Semantics::Finite, LIMITS);
        products.similarities(&candidates);
        products.drifts(&candidates);
        let counts = products.counts();
        assert!(counts.products > 30, "{counts:?}");
        assert_eq!(counts.failures, 0, "{counts:?}");
        let found = products.log_counts(&shared);
        let expected = Counter::new(&phi, Semantics::Finite, LIMITS).log_counts(&shared);
        for ((formula, found), expected) in shared.iter().zip(found).zip(expected) {
            let (found, expected) = (found.unwrap(), expected.unwrap());
            assert!(
                found == expected || (found - expected).abs() < 1e-11,
                "{formula}: {found} against {expected}"
            );
            accepting += usize::from(found.is_finite());
        }
    }
    assert!(accepting > 600, "{accepting} conjunctions accept a word");
}

#[test]
fn a_conjunction_with_no_product_is_translated() {
    let test = "a_conjunction_with_no_product_is_translated";
    if !have(&["ltlf2dfa", "ganak"], test) {
        return;
    }
    // 21 atoms are past the product's truth tables, so φ & φ' is translated
    // as it was. φ fixes the first letter and φ' frees one atom of it.
    let all = |n: usize| {
        let atoms: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
        parse(&atoms.join(" & "))
    };
    let mut counter = Counter::new(&all(21), Semantics::Finite, LIMITS);
    let found = counter.similarities(&[all(20)]);
    let counts = counter.counts();
    assert_eq!((counts.products, counts.failures), (0, 0), "{counts:?}");
    let narrow = (0..BOUND as i32).map(|n| 2f64.powi(21 * n)).sum::<f64>();
    let narrow = narrow.log2();
    let expected = similarity_from_logs(narrow, narrow + 1.0, narrow);
    assert!((found[0] - expected).abs() < 1e-12, "{found:?} {expected}");
}
