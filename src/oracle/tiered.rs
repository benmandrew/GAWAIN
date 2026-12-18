//! The tiered oracle: the cheap tiers in front of a complete [`Backend`].
//!
//! [`Oracle::check`] tries, in order, and stops at the first answer:
//!
//! 0. a memo of earlier verdicts, keyed on [`Formula::canonical`] (built
//!    with [`Formula::canonical_shared`]);
//! 1. the stored runs of M ([`LassoCache::refutes`]), which can only refute;
//! 2. the known truths of M: the fingerprint prefilter
//!    ([`KnownTruths::may_imply`]), then Spot on the truths that survive it:
//!    its rewriting rules first ([`syntactic_implications`]), and the
//!    complete check ([`implications`]) under [`COMPLETE_CHECK_BUDGET`] only
//!    when the rules prove nothing. This tier can only prove;
//! 3. the back end.
//!
//! Every answer feeds the tiers in front of it. A failure's lasso goes into
//! the lasso cache, and a back-end truth into the known truths, from which it
//! evicts every stored truth Spot's rewriting rules prove it implies.
//! Eviction only keeps the store small, so it never runs the complete check,
//! which on long formulas costs more than the model checker. `Unknown` is
//! memoised too, so a run asks the back end once per formula: under the
//! fixed limits of one run, a repeat ended `Unknown` every time it was
//! measured, and on four BEEM models repeats took 33–82% of a run's wall
//! time (see "Unknown verdicts" in `docs/dev/oracle-measurements.md`).
//! An `Unknown` given once the run's cutoff has come
//! ([`super::process::set_cutoff`]) is the exception: it says nothing about
//! the formula, so a later phase with a later cutoff asks again.
//! `Unknown` feeds no other tier. See "Recommended oracle" in
//! `docs/dev/oracle-performance.md`, `docs/dev/oracle.md` and the eviction
//! measurements in `docs/dev/oracle-measurements.md`.
//!
//! [`Oracle::check_all`] runs tier 2's Spot execs once for a list of
//! queries, so a generation pays one exec start where it paid one per query.
//!
//! [`Oracle::memo_only`] keeps tier 0 and the back end and drops tiers 1
//! and 2, for a back end that answers in process faster than they do: a
//! trace set answers in microseconds, and one Spot exec costs milliseconds
//! (see "Trace sets" in `docs/dev/oracle.md`).

use std::collections::{HashMap, HashSet};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use super::process::{past_cutoff, Limits};
use super::spot::{implications, syntactic_implications};
use super::{Backend, KnownTruths, Lasso, LassoCache, Semantics, Verdict, Words};
use crate::ltl::{CanonicalMemo, Formula};

/// How many queries each tier answered, and what the slow tiers cost.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counters {
    /// Calls to [`Oracle::check`].
    pub queries: u64,
    /// Queries answered by the memo (tier 0).
    pub memo_hits: u64,
    /// Queries refuted by a stored lasso (tier 1).
    pub lasso_hits: u64,
    /// Queries proved from a known truth (tier 2).
    pub implication_hits: u64,
    /// `ltlfilt` execs, for tier 2 and for evicting implied truths.
    pub spot_calls: u64,
    /// `ltlfilt` execs that answered "unknown", read as "nothing proved".
    pub spot_errors: u64,
    /// Queries that reached the back end (tier 3).
    pub backend_calls: u64,
    /// Back-end calls that answered [`Verdict::Unknown`].
    pub backend_unknowns: u64,
    /// The time spent inside back-end calls.
    pub backend_time: Duration,
    /// The time spent in `ltlfilt` execs.
    pub spot_time: Duration,
    /// The time spent checking queries against stored lassos (tier 1).
    pub lasso_time: Duration,
}

/// A model-checking oracle for one fixed model, with `B` as its last tier.
pub struct Oracle<B> {
    backend: B,
    /// Verdicts by canonical query. A `Fails` holds its own copy of the
    /// lasso, a `Vec` of `BTreeSet`s: about 7 KB for a 32-step trace with
    /// 8 of 16 atoms true at each step, so a few hundred MB if all of
    /// 36,000 queries fail. The trace-set back end could hand out one
    /// shared copy of each stored trace instead, but a lasso is several
    /// times smaller than a full copy of a large formula, which the keys
    /// no longer are.
    memo: HashMap<Formula, Verdict>,
    /// The canonical forms behind `memo`'s keys. Queries share most of
    /// their trees with earlier ones, and the keys live as long as the
    /// oracle, so they share canonical subtrees rather than each being a
    /// full copy.
    canonical: CanonicalMemo,
    lassos: LassoCache,
    truths: KnownTruths,
    spot_limits: Limits,
    counters: Counters,
    /// Where [`Oracle::check`] copies the counters after each query.
    published: Option<&'static Mutex<Counters>>,
    /// Whether tiers 1 and 2 run.
    cheap_tiers: bool,
    /// What [`Oracle::check_all`]'s Spot execs found, by canonical query,
    /// while its queries run.
    batch: HashMap<Formula, Batched>,
    /// The truths [`Oracle::check_all`] learned from the back end, whose
    /// evictions wait for one exec at the end of the batch; `None` outside
    /// a batch.
    learned: Option<Vec<Formula>>,
}

/// The checks of a batch for one query: the index of the first stored
/// lasso it may violate, the truths it was checked against, whether the rules proved
/// one of them implies it, and what the complete check found when the
/// rules did not, if it ran.
struct Batched {
    lassos: usize,
    truths: HashSet<Formula>,
    proved: bool,
    complete: Option<bool>,
}

impl<B: Backend> Oracle<B> {
    /// An oracle with empty caches. `words` must be sampled over the model's
    /// atoms; `spot_limits` bound each `ltlfilt` exec.
    pub fn new(backend: B, words: Words, spot_limits: Limits) -> Self {
        Oracle {
            backend,
            memo: HashMap::new(),
            canonical: CanonicalMemo::default(),
            lassos: LassoCache::new(),
            truths: KnownTruths::new(words),
            spot_limits,
            counters: Counters::default(),
            published: None,
            cheap_tiers: true,
            batch: HashMap::new(),
            learned: None,
        }
    }

    /// An oracle whose only cheap tier is the memo. Tiers 1 and 2 never
    /// answer and are never fed, so no query starts Spot.
    pub fn memo_only(backend: B) -> Self {
        let unused = Limits {
            timeout: std::time::Duration::ZERO,
            memory_bytes: 0,
        };
        let words = Words::sample(std::iter::empty::<&str>(), 0);
        Oracle {
            cheap_tiers: false,
            ..Oracle::new(backend, words, unused)
        }
    }

    /// The counters so far.
    pub fn counters(&self) -> Counters {
        self.counters
    }

    /// Copies the counters to `to` after each query from now on, for a
    /// thread that reports them while this one runs.
    pub fn publish_counters(&mut self, to: &'static Mutex<Counters>) {
        self.published = Some(to);
    }

    /// The back end, for its own counts.
    pub fn backend(&self) -> &B {
        &self.backend
    }

    /// The semantics of the back end's runs, which every Spot call about
    /// this model must use.
    pub fn semantics(&self) -> Semantics {
        self.backend.semantics()
    }

    /// The runs of M to grade against (`search::grade`), oldest first: every
    /// run of M when the back end lists them ([`Backend::runs`]), else the
    /// runs stored by tier 1, each of which refuted some earlier query.
    /// Either list only grows.
    pub fn lassos(&self) -> &[Lasso] {
        self.backend.runs().unwrap_or(self.lassos.lassos())
    }

    /// [`Oracle::check`] on each of `formulas` in order, with tier 2 run
    /// first for all of them in two execs. Each query that the memo and the
    /// lassos do not answer is paired with the truths stored now. One exec
    /// of the rules takes every pair, and one exec of the complete check
    /// the pairs of the queries the rules left, with 250 ms
    /// per query. The queries then run one by one. A query the batch proved
    /// holds, and tier 2 checks any other query only against the truths
    /// stored since. One exec costs about 13 ms to start, so this saves
    /// about one start per query. A batch exec that fails leaves its
    /// queries to their own execs.
    ///
    /// Verdicts are those of [`Oracle::check`] in turn whenever the back end
    /// never answers `Unknown`. Tier 2 proves only truths, so the lassos
    /// stored follow the same sequence, but the truths stored can differ:
    /// the batch may prove a query from a truth evicted later, or within a
    /// budget its own exec would have exceeded. With `Unknown`, such a query
    /// holds where `check` would have asked the back end.
    pub fn check_all(&mut self, formulas: &[Formula]) -> Vec<Verdict> {
        if self.cheap_tiers {
            self.prefetch(formulas);
            self.learned = Some(Vec::new());
        }
        let verdicts = formulas.iter().map(|f| self.check(f)).collect();
        self.batch.clear();
        if let Some(learned) = self.learned.take() {
            self.evict_implied(&learned);
        }
        verdicts
    }

    /// Fills [`Oracle::batch`] for the queries of `formulas` that tier 0
    /// does not answer now. Every query gets an entry, so that
    /// [`Oracle::check`] skips the lassos already checked: those it
    /// satisfied, up to the one that refutes it.
    fn prefetch(&mut self, formulas: &[Formula]) {
        let lassos = self.lassos.lassos().len();
        let checked_only = |lassos| Batched {
            lassos,
            truths: HashSet::new(),
            proved: false,
            complete: None,
        };
        let mut queries: Vec<(Formula, &Formula, Vec<Formula>)> = Vec::new();
        let mut seen = HashSet::new();
        for formula in formulas {
            let key = formula.canonical_shared(&mut self.canonical);
            if self.memo.contains_key(&key) || !seen.insert(key.clone()) {
                continue;
            }
            let started = Instant::now();
            let refuter = self.lassos.first_violation(formula, 0);
            self.counters.lasso_time += started.elapsed();
            match refuter {
                Some(i) => drop(self.batch.insert(key, checked_only(i))),
                None => {
                    let truths = self.truths.may_imply(formula).cloned().collect();
                    queries.push((key, formula, truths));
                }
            }
        }
        let pairs: Vec<_> = (queries.iter())
            .flat_map(|(_, formula, truths)| truths.iter().map(move |t| (t, *formula)))
            .collect();
        let rules = match pairs.is_empty() {
            true => None,
            false => self.spot_batch(syntactic_implications, &pairs, self.spot_limits),
        };
        let Some(proved) = rules else {
            // Nothing checked by Spot: each query keeps only its lassos.
            for (key, _, _) in queries {
                self.batch.insert(key, checked_only(lassos));
            }
            return;
        };
        let mut proved = proved.into_iter();
        let proved: Vec<bool> = (queries.iter())
            .map(|(_, _, truths)| (proved.by_ref().take(truths.len())).fold(false, |a, p| a | p))
            .collect();
        // The complete check, once for every query the rules left, with
        // each query's budget.
        let left: Vec<usize> = (0..queries.len())
            .filter(|&i| !proved[i] && !queries[i].2.is_empty())
            .collect();
        let q = &queries;
        let pairs: Vec<_> = (left.iter())
            .flat_map(|&i| q[i].2.iter().map(move |t| (t, q[i].1)))
            .collect();
        let limits = Limits {
            timeout: (self.spot_limits.timeout).min(COMPLETE_CHECK_BUDGET * left.len() as u32),
            ..self.spot_limits
        };
        let complete = match pairs.is_empty() {
            true => None,
            false => self.spot_batch(implications, &pairs, limits),
        };
        let mut found = vec![None; queries.len()];
        if let Some(complete) = complete {
            let mut complete = complete.into_iter();
            for &i in &left {
                let n = queries[i].2.len();
                found[i] = Some((complete.by_ref().take(n)).fold(false, |a, p| a | p));
            }
        }
        for (((key, _, truths), proved), complete) in queries.into_iter().zip(proved).zip(found) {
            let truths = truths.into_iter().collect();
            self.batch.insert(
                key,
                Batched {
                    lassos,
                    truths,
                    proved,
                    complete,
                },
            );
        }
    }

    /// Decides whether the model satisfies `formula`, cheapest tier first.
    pub fn check(&mut self, formula: &Formula) -> Verdict {
        let verdict = self.decide(formula);
        if let Some(published) = self.published {
            *published.lock().expect("the published counters") = self.counters;
        }
        verdict
    }

    /// [`Oracle::check`], before its counters are published.
    fn decide(&mut self, formula: &Formula) -> Verdict {
        self.counters.queries += 1;
        let key = formula.canonical_shared(&mut self.canonical);
        if let Some(verdict) = self.memo.get(&key) {
            self.counters.memo_hits += 1;
            return verdict.clone();
        }
        let started = Instant::now();
        let checked = self.batch.get(&key).map_or(0, |b| b.lassos);
        let refuted = match self.cheap_tiers {
            true => self.lassos.refutes_from(formula, checked).cloned(),
            false => None,
        };
        self.counters.lasso_time += started.elapsed();
        let verdict = if let Some(lasso) = refuted {
            self.counters.lasso_hits += 1;
            Verdict::Fails(lasso)
        } else if self.cheap_tiers && self.implied_by_a_truth(formula, &key) {
            self.counters.implication_hits += 1;
            Verdict::Holds
        } else {
            self.counters.backend_calls += 1;
            let started = Instant::now();
            let verdict = self.backend.check(formula);
            self.counters.backend_time += started.elapsed();
            match verdict {
                Verdict::Holds => {
                    if self.cheap_tiers {
                        self.learn_truth(formula);
                    }
                    Verdict::Holds
                }
                Verdict::Fails(lasso) => {
                    if self.cheap_tiers {
                        self.lassos.insert(lasso.clone());
                    }
                    Verdict::Fails(lasso)
                }
                Verdict::Unknown(reason) => {
                    self.counters.backend_unknowns += 1;
                    Verdict::Unknown(reason)
                }
            }
        };
        if !(matches!(verdict, Verdict::Unknown(_)) && past_cutoff()) {
            self.memo.insert(key, verdict.clone());
        }
        verdict
    }

    /// Tier 2: does Spot prove that some known truth implies `formula`?
    /// The rewriting rules go first; the complete check runs only when they
    /// prove nothing, and for at most [`COMPLETE_CHECK_BUDGET`].
    /// A query in [`Oracle::batch`] skips the checks the batch made on the
    /// truths it checked.
    fn implied_by_a_truth(&mut self, formula: &Formula, key: &Formula) -> bool {
        let batched = self.batch.remove(key);
        if batched.as_ref().is_some_and(|b| b.proved) {
            return true;
        }
        let survivors: Vec<Formula> = self.truths.may_imply(formula).cloned().collect();
        let fresh: Vec<_> = (survivors.iter())
            .filter(|t| batched.as_ref().is_none_or(|b| !b.truths.contains(*t)))
            .map(|truth| (truth, formula))
            .collect();
        if self
            .spot(syntactic_implications, &fresh, self.spot_limits)
            .contains(&true)
        {
            return true;
        }
        let pairs: Vec<_> = match batched.as_ref().map(|b| (b.complete, &b.truths)) {
            Some((Some(true), _)) => return true,
            Some((Some(false), checked)) => (survivors.iter())
                .filter(|t| !checked.contains(*t))
                .map(|truth| (truth, formula))
                .collect(),
            _ => survivors.iter().map(|truth| (truth, formula)).collect(),
        };
        let limits = Limits {
            timeout: self.spot_limits.timeout.min(COMPLETE_CHECK_BUDGET),
            ..self.spot_limits
        };
        self.spot(implications, &pairs, limits).contains(&true)
    }

    /// Adds a back-end truth, and drops each stored truth that Spot's
    /// rewriting rules prove it implies. A stored truth that the new one
    /// implies but the rules miss stays: that costs a larger store and never
    /// a wrong answer.
    /// Within [`Oracle::check_all`] the drop waits for the end of the batch.
    fn learn_truth(&mut self, truth: &Formula) {
        self.truths.insert(truth.clone());
        match &mut self.learned {
            Some(learned) => learned.push(truth.clone()),
            None => self.evict_implied(std::slice::from_ref(truth)),
        }
    }

    /// One exec of the rules over each of `learned` against the stored
    /// truths it may imply, then drops each one proved implied. A pair whose
    /// stronger truth is already dropped is skipped, so two equivalent
    /// truths never drop each other.
    fn evict_implied(&mut self, learned: &[Formula]) {
        let pairs: Vec<(Formula, Formula)> = learned
            .iter()
            .flat_map(|truth| {
                self.truths
                    .may_be_implied_by(truth)
                    .map(move |weaker| (truth.clone(), weaker.clone()))
            })
            .collect();
        let refs: Vec<_> = pairs.iter().map(|(s, w)| (s, w)).collect();
        let proved = self.spot(syntactic_implications, &refs, self.spot_limits);
        let mut dropped = HashSet::new();
        for ((stronger, weaker), proved) in pairs.iter().zip(proved) {
            if proved && !dropped.contains(stronger) && dropped.insert(weaker.clone()) {
                self.truths.remove(weaker);
            }
        }
    }

    /// One exec of `check` over a batch's `pairs`, or `None` if it failed,
    /// so that each query falls back to its own exec.
    fn spot_batch(
        &mut self,
        check: Check,
        pairs: &[(&Formula, &Formula)],
        limits: Limits,
    ) -> Option<Vec<bool>> {
        self.counters.spot_calls += 1;
        let started = Instant::now();
        let proved = check(pairs, self.backend.semantics(), limits);
        self.counters.spot_time += started.elapsed();
        if proved.is_err() {
            self.counters.spot_errors += 1;
        }
        proved.ok()
    }

    /// One `ltlfilt` exec of `check` over `pairs`, with "unknown" read as
    /// nothing proved. No exec for an empty batch.
    fn spot(&mut self, check: Check, pairs: &[(&Formula, &Formula)], limits: Limits) -> Vec<bool> {
        if pairs.is_empty() {
            return Vec::new();
        }
        self.counters.spot_calls += 1;
        let semantics = self.backend.semantics();
        let started = Instant::now();
        let proved = check(pairs, semantics, limits);
        self.counters.spot_time += started.elapsed();
        proved.unwrap_or_else(|_| {
            self.counters.spot_errors += 1;
            vec![false; pairs.len()]
        })
    }
}

/// [`implications`] or [`syntactic_implications`].
type Check = fn(&[(&Formula, &Formula)], Semantics, Limits) -> Result<Vec<bool>, String>;

/// The longest a tier 2 lookup waits on Spot's complete check. On the LMCS
/// and RERS candidate streams every proof it found that the rewriting rules
/// missed took at most 17 ms, while its refutations of long production-cell
/// formulas ran to the 60 s limit, far past the model checker it stands in
/// front of. See "Tier 2 eviction" in `docs/dev/oracle-measurements.md`.
const COMPLETE_CHECK_BUDGET: Duration = Duration::from_millis(250);

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use crate::oracle::{Lasso, Valuation};

    fn f(text: &str) -> Formula {
        text.parse().unwrap()
    }

    /// A lasso from strings of atom letters, as in `lasso.rs`.
    fn lasso(prefix: &[&str], cycle: &[&str]) -> Lasso {
        let positions = |letters: &[&str]| -> Vec<Valuation> {
            letters
                .iter()
                .map(|s| s.chars().map(|c| c.to_string().into()).collect())
                .collect()
        };
        Lasso::new(positions(prefix), positions(cycle)).unwrap()
    }

    /// The model whose only run is `a` at the start and nothing after, as a
    /// back end that counts its calls. It answers `Unknown` for any formula
    /// that mentions `u`.
    struct Fake {
        calls: usize,
    }

    impl Backend for Fake {
        fn check(&mut self, formula: &Formula) -> Verdict {
            self.calls += 1;
            let text = formula.to_string();
            if text.split(|c: char| !c.is_alphanumeric()).any(|w| w == "u") {
                return Verdict::Unknown("no verdict for u".into());
            }
            let run = lasso(&["a"], &[""]);
            if run.satisfies(formula) {
                Verdict::Holds
            } else {
                Verdict::Fails(run)
            }
        }
    }

    fn oracle() -> Oracle<Fake> {
        let limits = Limits {
            timeout: Duration::from_secs(10),
            memory_bytes: 1 << 30,
        };
        Oracle::new(Fake { calls: 0 }, Words::sample(["a", "b"], 7), limits)
    }

    #[test]
    fn a_repeat_is_answered_by_the_memo_up_to_canonical_form() {
        let mut oracle = oracle();
        assert_eq!(oracle.check(&f("a & !b")), Verdict::Holds);
        assert_eq!(oracle.check(&f("!b & a")), Verdict::Holds);
        assert_eq!(oracle.check(&f("!!(a & !b)")), Verdict::Holds);
        assert!(matches!(oracle.check(&f("G a")), Verdict::Fails(_)));
        assert!(matches!(oracle.check(&f("G a")), Verdict::Fails(_)));
        assert_eq!(oracle.backend.calls, 2);
        let counters = oracle.counters();
        assert_eq!(counters.queries, 5);
        assert_eq!(counters.memo_hits, 3);
        assert_eq!(counters.backend_calls, 2);
    }

    #[test]
    fn unknown_is_memoised() {
        let mut oracle = oracle();
        for _ in 0..3 {
            assert!(matches!(oracle.check(&f("F u")), Verdict::Unknown(_)));
        }
        assert_eq!(oracle.backend.calls, 1);
        let counters = oracle.counters();
        assert_eq!(counters.memo_hits, 2);
        assert_eq!(counters.backend_unknowns, 1);
    }

    #[test]
    fn a_failure_refutes_a_weaker_failing_candidate_without_the_back_end() {
        let mut oracle = oracle();
        let Verdict::Fails(run) = oracle.check(&f("G a")) else {
            panic!("G a fails on the model");
        };
        // G (a | b) is weaker than G a and fails on the same run.
        assert_eq!(oracle.check(&f("G (a | b)")), Verdict::Fails(run.clone()));
        assert_eq!(oracle.check(&f("F b")), Verdict::Fails(run));
        assert_eq!(oracle.backend.calls, 1);
        let counters = oracle.counters();
        assert_eq!(counters.lasso_hits, 2);
        assert_eq!(counters.backend_calls, 1);
        // A lasso never refutes a truth, which still reaches the back end.
        assert_eq!(oracle.check(&f("F !a")), Verdict::Holds);
        assert_eq!(oracle.backend.calls, 2);
    }

    #[test]
    fn a_truth_the_prefilter_rules_out_never_reaches_spot() {
        let mut oracle = oracle();
        // No stored truth yet, so no Spot call.
        assert_eq!(oracle.check(&f("a")), Verdict::Holds);
        // The fingerprint shows `a` does not imply `F G !b`, so this goes
        // to the back end with no Spot call either.
        assert_eq!(oracle.check(&f("F G !b")), Verdict::Holds);
        let counters = oracle.counters();
        assert_eq!(counters.spot_calls, 0);
        assert_eq!(counters.implication_hits, 0);
        assert_eq!(counters.backend_calls, 2);
    }

    #[test]
    fn memo_only_sends_every_new_query_to_the_back_end() {
        let mut oracle = Oracle::memo_only(Fake { calls: 0 });
        assert!(matches!(oracle.check(&f("G a")), Verdict::Fails(_)));
        // Tier 1 would refute this one from the stored run.
        assert!(matches!(oracle.check(&f("G (a | b)")), Verdict::Fails(_)));
        assert_eq!(oracle.check(&f("a | b")), Verdict::Holds);
        // Tier 2 would ask Spot about this one.
        assert_eq!(oracle.check(&f("a | X b")), Verdict::Holds);
        assert_eq!(oracle.check(&f("b | a")), Verdict::Holds);
        let counters = oracle.counters();
        assert_eq!(counters.queries, 5);
        assert_eq!(counters.memo_hits, 1);
        assert_eq!(counters.backend_calls, 4);
        assert_eq!(counters.lasso_hits + counters.implication_hits, 0);
        assert_eq!(counters.spot_calls, 0);
    }

    /// Every stored truth: each one may imply `true`.
    fn truths(oracle: &Oracle<Fake>) -> Vec<Formula> {
        oracle.truths.may_imply(&Formula::tt()).cloned().collect()
    }

    #[test]
    fn spot_proves_from_a_truth_and_evicts_weaker_truths() {
        if !have_ltlfilt("spot_proves_from_a_truth_and_evicts_weaker_truths") {
            return;
        }
        let mut oracle = oracle();
        assert_eq!(oracle.check(&f("a | b")), Verdict::Holds);
        // The fingerprint rules out `a | b` => `a & !b`, so the back end
        // answers; Spot then proves the new truth implies the old one.
        assert_eq!(oracle.check(&f("a & !b")), Verdict::Holds);
        assert_eq!(truths(&oracle), [f("a & !b")]);
        assert_eq!(oracle.counters().spot_calls, 1);
        // Spot proves this one from the stored truth.
        assert_eq!(oracle.check(&f("a | X b")), Verdict::Holds);
        let counters = oracle.counters();
        assert_eq!(counters.implication_hits, 1);
        assert_eq!(counters.spot_calls, 2);
        assert_eq!(counters.backend_calls, 2);
        assert_eq!(oracle.backend.calls, 2);
        // A truth Spot cannot prove implies the stored one does not evict it.
        assert_eq!(oracle.check(&f("F !a")), Verdict::Holds);
        assert_eq!(truths(&oracle), [f("a & !b"), f("F !a")]);
    }

    #[test]
    fn a_batch_gives_the_verdicts_of_one_query_at_a_time_in_fewer_execs() {
        if !have_ltlfilt("a_batch_gives_the_verdicts_of_one_query_at_a_time_in_fewer_execs") {
            return;
        }
        // The rules prove `a | X b` from `a & !b`, only the complete check
        // proves `G !b` from STRONG, `F !a` and `X !a` need the back end,
        // `G a` fails there and `X a` then fails on its lasso; the rest
        // repeat earlier queries.
        let queries: Vec<Formula> = ["a | X b", "G !b", "F !a", "G a", "X a", "a | X b", "X !a"]
            .into_iter()
            .map(f)
            .collect();
        let (mut one, mut batch) = (oracle(), oracle());
        for oracle in [&mut one, &mut batch] {
            assert_eq!(oracle.check(&f("a & !b")), Verdict::Holds);
            assert_eq!(oracle.check(&f(STRONG)), Verdict::Holds);
        }
        let before = one.counters().spot_calls;
        let alone: Vec<Verdict> = queries.iter().map(|q| one.check(q)).collect();
        assert_eq!(batch.check_all(&queries), alone);
        let (one, batch) = (one.counters(), batch.counters());
        for (a, b) in [
            (one.memo_hits, batch.memo_hits),
            (one.lasso_hits, batch.lasso_hits),
            (one.implication_hits, batch.implication_hits),
            (one.backend_calls, batch.backend_calls),
        ] {
            assert_eq!(a, b, "{one:?} against {batch:?}");
        }
        assert_eq!(one.implication_hits, 2);
        assert!(
            batch.spot_calls - before < one.spot_calls - before,
            "{one:?} against {batch:?}"
        );
    }

    #[test]
    fn a_batch_evicts_the_truths_it_learns_in_one_exec() {
        if !have_ltlfilt("a_batch_evicts_the_truths_it_learns_in_one_exec") {
            return;
        }
        // Each query goes to the back end and holds, and implies the one
        // before it.
        let queries: Vec<Formula> = ["a | b", "a & !b", "a & !b & X !a"]
            .into_iter()
            .map(f)
            .collect();
        let (mut one, mut batch) = (oracle(), oracle());
        let alone: Vec<Verdict> = queries.iter().map(|q| one.check(q)).collect();
        assert_eq!(batch.check_all(&queries), alone);
        assert_eq!(truths(&batch), [f("a & !b & X !a")]);
        assert_eq!(truths(&batch), truths(&one));
        assert_eq!(batch.counters().backend_calls, 3);
        let (one, batch) = (one.counters(), batch.counters());
        assert!(
            batch.spot_calls < one.spot_calls,
            "{one:?} against {batch:?}"
        );
    }

    fn have_ltlfilt(test: &str) -> bool {
        let on_path = std::env::var_os("PATH")
            .is_some_and(|p| std::env::split_paths(&p).any(|d| d.join("ltlfilt").is_file()));
        if !on_path {
            eprintln!("skipping {test}: no ltlfilt");
        }
        on_path
    }

    /// `STRONG` implies `G !b`, and both hold on the fake model, but only
    /// Spot's complete check proves the implication, not its rewriting rules.
    const STRONG: &str = "a & !b & G (!b -> X !b)";

    #[test]
    fn eviction_runs_only_the_rewriting_rules() {
        if !have_ltlfilt("eviction_runs_only_the_rewriting_rules") {
            return;
        }
        let mut oracle = oracle();
        assert_eq!(oracle.check(&f("G !b")), Verdict::Holds);
        // The fingerprint rules out `G !b` => STRONG, so the back end
        // answers, and one exec of the rules fails to prove STRONG => G !b.
        assert_eq!(oracle.check(&f(STRONG)), Verdict::Holds);
        let counters = oracle.counters();
        assert_eq!(counters.backend_calls, 2);
        assert_eq!(counters.spot_calls, 1);
        // So the implied truth stays, which is sound, only larger.
        assert_eq!(truths(&oracle), [f("G !b"), f(STRONG)]);
    }

    #[test]
    fn a_lookup_falls_back_to_the_complete_check() {
        if !have_ltlfilt("a_lookup_falls_back_to_the_complete_check") {
            return;
        }
        let mut oracle = oracle();
        assert_eq!(oracle.check(&f(STRONG)), Verdict::Holds);
        // The rules prove nothing, so the complete check runs and proves it.
        assert_eq!(oracle.check(&f("G !b")), Verdict::Holds);
        let counters = oracle.counters();
        assert_eq!(counters.implication_hits, 1);
        assert_eq!(counters.backend_calls, 1);
        assert_eq!(counters.spot_calls, 2);
        // When the rules prove it, the complete check never runs.
        assert_eq!(oracle.check(&f("a | X b")), Verdict::Holds);
        assert_eq!(oracle.counters().spot_calls, 3);
        assert_eq!(oracle.counters().implication_hits, 2);
    }
}
