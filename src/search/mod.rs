//! The repair search: a genetic loop over single LTL formulas, scored by
//! the oracle and selected under NSGA-II, then an output gate that keeps
//! only true, non-trivial, maximal repairs of the input, each flagged with
//! whether it weakens the input.
//!
//! One generation breeds one offspring per population slot (crossover, then
//! mutation, then `simplify`), filters them (repeats, bloat, validity),
//! scores the survivors (status, syntactic and model-counting similarity,
//! or under [`Objectives::Axes`] strength and closeness in place of the
//! latter),
//! pools them with their parents, regrades the pool's status against the
//! runs of M stored so far ([`grade`]), and keeps the population size by
//! PEREDUR's `nsga2-apportion` step. See `docs/dev/search.md`.
//!
//! [`random_search`] is the baseline without selection: the same breeding,
//! filters and scores, with each parent drawn uniformly from every
//! candidate kept so far, and one NSGA-II cut at the end.
//! [`Params::archive`] gives the genetic search an archive of every holder
//! it sees, pooled with the final population before the same cut, and
//! [`Params::archive_parents`] lets that archive breed.
//! [`Params::semantic_dedup`] keeps one member per semantic class at each
//! selection, against the population's crowding.
//! [`Params::mutate_first`] swaps the two breeding steps and crosses only
//! with a partner distinct from the parent.
//!
//! Three of PEREDUR's order-directed features are opt-in arms here, each off
//! by default: [`Steering::Gated`] picks the monotone direction from the
//! parent's status, [`Params::demotion`] moves a strictly implied holder
//! one front down ([`demotion`]), and [`gate_climbed`] climbs each repair
//! through proved strengthenings before the gate's last maximality step.
//! See "PEREDUR's order features" in `docs/dev/order-search.md`.

pub mod demotion;
pub mod grade;
pub mod nsga2;
mod operators;
mod refuter;
mod rng;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

pub use demotion::{Demoter, DemotionCounts};
pub use grade::{GradeCounts, Grader, Status};
pub use operators::{
    crossover, monotone_outcomes, monotone_outcomes_sited, monotone_rewrite, mutate, site_extremes,
    Direction, RuleSet,
};
use refuter::{Prints, Refuter};
pub use rng::Rng;

pub use crate::count::Objectives;
use crate::count::{Counter, Counts, Drift};
use crate::ltl::{BinaryOp, CanonicalMemo, Formula, Node, UnaryOp};
use crate::oracle::process::{cut_calls, cutoff, past_cutoff, set_cutoff, Limits};
use crate::oracle::{
    implications_each, simplifications, Backend, Oracle, Packed, Semantics, Verdict,
};

/// The chance that an offspring is mutated, PEREDUR's `mutation_rate`.
const MUTATION_RATE: f64 = 1.0;
/// The largest offspring kept, as a multiple of the input's size, PEREDUR's
/// bloat-cap default.
const BLOAT_RATIO: usize = 2;

/// The index of the status objective: 1 when M satisfies the candidate,
/// below 1 otherwise (see [`Status`]).
pub const STATUS: usize = 0;
/// The index of the syntactic-similarity objective.
pub const SIMILARITY: usize = 1;
/// The index of the model-counting similarity objective (see
/// [`crate::count`]), or of strength under [`Objectives::Axes`].
pub const SEMANTIC: usize = 2;
/// The index of the closeness objective, 1 − share, present only under
/// [`Objectives::Axes`].
pub const CLOSENESS: usize = 3;

/// The size of a run.
#[derive(Clone, Copy, Debug)]
pub struct Params {
    /// Generations to breed.
    pub generations: usize,
    /// Individuals in the population, at least 1.
    pub population: usize,
    /// How a candidate that does not hold is scored.
    pub status: Status,
    /// The chance that an offspring is crossed with a parent, in [0, 1].
    /// PEREDUR's `crossover_rate` default is 0.1.
    pub crossover_rate: f64,
    /// The chance that a mutation is a [`monotone_rewrite`], in [0, 1].
    /// PEREDUR's `p_monotone` default is 0.25.
    pub p_monotone: f64,
    /// How a monotone rewrite picks its direction.
    pub steering: Steering,
    /// The monotone rules mutation draws from.
    pub rules: RuleSet,
    /// Whether a holder that another holder of the pool strictly implies
    /// moves one front down at selection ([`demotion`]). [`random_search`]
    /// has no selection during the run, so it ignores this.
    pub demotion: bool,
    /// Whether [`search`] pools its final population with its archive, the
    /// distinct holders seen during the run, before one last [`select`].
    /// [`random_search`] always cuts its own archive, so it ignores this.
    pub archive: bool,
    /// The chance that a slot of [`search`] breeds from a holder drawn
    /// uniformly from its archive instead of from the slot's own member, in
    /// [0, 1], as ε-MOEA draws one parent from its archive. At 0 the archive
    /// breeds nothing and no draw is made. [`random_search`] ignores this.
    pub archive_parents: f64,
    /// Whether [`search`]'s selection keeps one member per semantic class,
    /// the members whose objectives agree on every index but
    /// [`SIMILARITY`], and ranks the others after every class's best, the
    /// member most similar to φ. [`random_search`] ignores this.
    pub semantic_dedup: bool,
    /// Whether a slot mutates its parent first and crosses the mutant
    /// second, as PEREDUR does, with a partner that is distinct from the
    /// parent: one whose [`Formula::canonical`] form differs. Off, a slot
    /// crosses first and its partner can be the parent or a copy of it.
    pub mutate_first: bool,
    /// Atoms that mutation draws besides φ's, such as the model's, so that
    /// a search can bring back an atom that φ has lost.
    pub vocabulary: &'static [Arc<str>],
    /// Where the search keeps what it has spent so far, for a thread that
    /// reports it while this one runs.
    pub spent: Option<&'static Mutex<Spent>>,
}

/// What a search has spent so far, as of its last completed step.
#[derive(Clone, Debug, Default)]
pub struct Spent {
    /// The candidates, as of the last generation scored.
    pub budget: Budget,
    /// The counter's work, as of the last batch counted. The wait is added
    /// only when the search ends.
    pub counts: Counts,
    /// The grader's work, as of the last selection.
    pub grading: GradeCounts,
}

impl Params {
    /// Applies `change` to [`Params::spent`] when it is asked for.
    fn record(&self, change: impl FnOnce(&mut Spent)) {
        if let Some(spent) = self.spent {
            change(&mut spent.lock().expect("the search's record"));
        }
    }

    /// The atoms that mutation draws from.
    fn atoms(&self, phi: &Formula) -> Vec<Arc<str>> {
        let mut atoms = phi.atoms();
        atoms.extend(self.vocabulary.iter().cloned());
        atoms.into_iter().collect()
    }

    /// A run of `generations` rounds of `population`, with the default
    /// status and PEREDUR's default rates.
    pub fn new(generations: usize, population: usize) -> Self {
        Params {
            generations,
            population,
            status: Status::default(),
            crossover_rate: 0.1,
            p_monotone: 0.25,
            steering: Steering::Coin,
            rules: RuleSet::Peredur,
            demotion: false,
            archive: false,
            archive_parents: 0.0,
            semantic_dedup: false,
            mutate_first: false,
            vocabulary: &[],
            spent: None,
        }
    }
}

/// How a monotone rewrite picks its direction. The coin is drawn under
/// every variant, so the rest of the random stream does not depend on it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Steering {
    /// A fair coin, as PEREDUR's default.
    #[default]
    Coin,
    /// Always [`Direction::Weaken`], the `weaken-walk` arm.
    Weaken,
    /// From the parent's status, as PEREDUR's `direction_gated`: a parent
    /// that holds strengthens and any other weakens. An unknown verdict
    /// scores below 1, so its parent weakens. A child that was crossed before its
    /// mutation keeps the coin, since its first parent's status says little
    /// about it. Under [`Params::mutate_first`] there is no such child.
    Gated,
}

/// A candidate with its objective vector, indexed by [`STATUS`],
/// [`SIMILARITY`] and [`SEMANTIC`], and under [`Objectives::Axes`] also
/// [`CLOSENESS`].
#[derive(Clone, Debug)]
pub struct Scored {
    /// The candidate φ'.
    pub formula: Formula,
    /// Its objectives, higher is better.
    pub objectives: Vec<f64>,
}

impl Scored {
    /// Whether the oracle proved M ⊨ φ'. Any other verdict scores below 1,
    /// so it reads as false here.
    pub fn holds(&self) -> bool {
        self.objectives[STATUS] == 1.0
    }
}

/// The counting thread of one search, which runs
/// [`Counter::objectives`] for every [`score`] call in it.
///
/// One thread per search, not per call, so the counter's allocations stay
/// in one malloc arena. With a thread per generation, glibc spread them
/// over new arenas, each keeping the automata freed into it, and RSS on the
/// Nim traces passed 3 GB in the search phase with about 590 MB live.
struct Counting {
    jobs: mpsc::Sender<Vec<Formula>>,
    results: mpsc::Receiver<Vec<Vec<f64>>>,
    wait: Duration,
}

impl Counting {
    /// Runs `body` with a counting thread over `counter`, then records in
    /// `counter` how long `body` waited for it. `done` sees the counter's
    /// work after each batch, on the counting thread.
    fn run<R>(
        counter: &mut Counter,
        done: impl Fn(Counts) + Send,
        body: impl FnOnce(&mut Counting) -> R,
    ) -> R {
        let (jobs, inbox) = mpsc::channel::<Vec<Formula>>();
        let (outbox, results) = mpsc::channel();
        let worker_counter = &mut *counter;
        let (result, wait) = std::thread::scope(|scope| {
            let worker = scope.spawn(move || {
                for candidates in inbox {
                    let objectives = worker_counter.objectives(&candidates);
                    done(worker_counter.counts());
                    if outbox.send(objectives).is_err() {
                        break;
                    }
                }
            });
            let mut counting = Counting {
                jobs,
                results,
                wait: Duration::ZERO,
            };
            let result = body(&mut counting);
            let wait = counting.wait;
            // Closing the channel ends the worker's loop.
            drop(counting);
            worker.join().expect("the counting thread");
            (result, wait)
        });
        counter.record_wait(wait);
        result
    }

    /// Hands `candidates` to the counting thread.
    fn start(&self, candidates: &[Formula]) {
        let sent = self.jobs.send(candidates.to_vec());
        sent.expect("the counting thread");
    }

    /// The model-counting objectives of the last batch started, adding the
    /// time since `since` to the wait.
    fn finish(&mut self, since: Instant) -> Vec<Vec<f64>> {
        let semantic = self.results.recv().expect("the counting thread");
        self.wait += since.elapsed();
        semantic
    }
}

/// Scores `candidates` against the input `phi`: the oracle's status,
/// syntactic similarity and the counter's [`Counter::objectives`]. The
/// counts run on
/// the counting thread while the oracle checks the candidates, so their
/// `ltl2tgba` exec overlaps the model checker's.
fn score<B: Backend>(
    candidates: Vec<Formula>,
    phi: &Formula,
    oracle: &mut Oracle<B>,
    counting: &mut Counting,
) -> Vec<Scored> {
    counting.start(&candidates);
    let statuses: Vec<f64> = (oracle.check_all(&candidates).into_iter())
        .map(|verdict| match verdict {
            Verdict::Holds => 1.0,
            // Unknown scores as a failure. The oracle memoises it, so a
            // formula that comes back costs nothing again.
            Verdict::Fails(_) | Verdict::Unknown(_) => 0.0,
        })
        .collect();
    let semantic = counting.finish(Instant::now());
    candidates
        .into_iter()
        .zip(statuses)
        .zip(semantic)
        .map(|((candidate, status), semantic)| {
            let similarity = candidate.syntactic_similarity(phi);
            Scored {
                formula: candidate,
                objectives: [vec![status, similarity], semantic].concat(),
            }
        })
        .collect()
}

/// What a search spent, in candidates.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Budget {
    /// Candidates bred, φ included: 1 + G × P for either search.
    pub bred: usize,
    /// Of those, the candidates that passed [`filter`] and were scored.
    pub scored: usize,
    /// What [`Params::demotion`] did, all zero when it is off.
    pub demotion: DemotionCounts,
    /// The distinct holders seen during the run, φ included when it holds,
    /// up to [`Formula::canonical`]: [`search`]'s archive, kept whether
    /// [`Params::archive`] pools it or not, and the holders in
    /// [`random_search`]'s archive.
    pub archive: usize,
    /// One entry per generation, φ's own score being generation 0.
    pub progress: Vec<Progress>,
    /// Whether the cutoff ([`set_cutoff`]) ended the search before its last
    /// generation.
    pub stopped: bool,
    /// Whether it came during a generation, which was then discarded and
    /// counts nowhere in this record.
    pub discarded: bool,
}

/// How far a search had come once a generation's candidates were scored and
/// the valid ones dropped, before selection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Progress {
    /// When that was.
    pub time: Instant,
    /// The distinct holders seen so far, counted as [`Budget::archive`]
    /// is. A holder is a repair unless the gate finds that it implies ¬φ.
    pub holders: usize,
}

impl Budget {
    /// Whether the cutoff has come, which ends the search. `bred` says
    /// whether it is asked after a generation was bred and scored.
    fn stops(&mut self, bred: bool) -> bool {
        self.stopped = past_cutoff();
        self.discarded = bred && self.stopped;
        self.stopped
    }

    /// Ends a generation after which `holders` distinct holders are known.
    fn end_generation(&mut self, holders: usize) {
        self.archive = holders;
        self.progress.push(Progress {
            time: Instant::now(),
            holders,
        });
    }
}

/// The distinct holders a [`search`] has seen, up to
/// [`Formula::canonical`], in the order first seen.
#[derive(Default)]
struct Archive {
    members: Vec<Scored>,
    seen: HashSet<Formula>,
    /// Lets a child's key share the canonical subtrees of its parents'.
    memo: CanonicalMemo,
}

impl Archive {
    /// Adds the holders of `scored` not seen before.
    fn record(&mut self, scored: &[Scored]) {
        for s in scored.iter().filter(|s| s.holds()) {
            if self.seen.insert(s.formula.canonical_shared(&mut self.memo)) {
                self.members.push(s.clone());
            }
        }
    }
}

/// The end-of-run step of [`Params::archive`]: `population` pooled with
/// `archive` and cut to `size` by [`select`], as [`random_search`] cuts its
/// archive. Every member of either is in the pool before the cut.
fn pool_archive(
    population: Vec<Scored>,
    archive: &[Scored],
    size: usize,
    status: Status,
    semantic_dedup: bool,
) -> Vec<Scored> {
    let mut pool = population;
    pool.extend_from_slice(archive);
    select_with(pool, size, status, None, semantic_dedup)
}

/// Runs the search from `phi` and returns the final population, best first,
/// with the cost of grading the status and the candidates spent. Mutation
/// draws atoms from `phi`'s atoms and [`Params::vocabulary`]. Under
/// [`Params::archive`] the final population is pooled with every distinct
/// holder seen and cut again by [`select`]; the archive breeds nothing, so
/// the run and its budget are those of the search without it.
///
/// Once the time of [`set_cutoff`] has come the search breeds no more and
/// discards a generation not yet scored and filtered, whose missing answers
/// would read as failures ([`Budget::stopped`]). So does [`random_search`].
pub fn search<B: Backend>(
    phi: &Formula,
    oracle: &mut Oracle<B>,
    counter: &mut Counter,
    invariant: &Formula,
    params: Params,
    spot_limits: Limits,
    rng: &mut Rng,
) -> (Vec<Scored>, GradeCounts, Budget) {
    assert!(params.population >= 1, "the population needs a member");
    let counted = |counts| params.record(|spent| spent.counts = counts);
    let atoms = params.atoms(phi);
    let mut grader = Grader::new(phi);
    // The stored lassos only grow, so the whole pool is regraded against
    // one set before it is ranked.
    let mut regrade = |pool: &mut Vec<Scored>, oracle: &Oracle<B>| {
        if params.status.graded() {
            grader.rescore(pool, oracle.lassos());
            params.record(|spent| spent.grading = grader.counts());
        }
    };
    let mut demoter =
        (params.demotion).then(|| Demoter::new(&atoms, oracle.semantics(), spot_limits));
    let mut archive = Archive::default();
    let (population, mut budget) = Counting::run(counter, counted, |counting| {
        let mut population = score(vec![phi.clone()], phi, oracle, counting);
        archive.record(&population);
        let mut budget = Budget {
            bred: 1,
            scored: 1,
            ..Budget::default()
        };
        budget.end_generation(archive.members.len());
        params.record(|spent| spent.budget = budget.clone());
        regrade(&mut population, oracle);
        population = select_with(
            population,
            params.population,
            params.status,
            demoter.as_mut(),
            params.semantic_dedup,
        );
        for _ in 0..params.generations {
            if budget.stops(false) {
                break;
            }
            let parents: Vec<&Scored> = (population.iter())
                .map(|member| {
                    if archive.members.is_empty() || !rng.chance(params.archive_parents) {
                        return member;
                    }
                    let drawn = rng.below(archive.members.len());
                    &archive.members[drawn]
                })
                .collect();
            let offspring = filter(breed(&parents, &population, &atoms, &params, rng), phi);
            let (bred, scored) = (parents.len(), offspring.len());
            let offspring = score(offspring, phi, oracle, counting);
            let kept = drop_valid(offspring, invariant, oracle.semantics(), spot_limits);
            if budget.stops(true) {
                break;
            }
            budget.bred += bred;
            budget.scored += scored;
            archive.record(&kept);
            budget.end_generation(archive.members.len());
            if let Some(demoter) = &demoter {
                budget.demotion = demoter.counts();
            }
            params.record(|spent| spent.budget = budget.clone());
            population.extend(kept);
            regrade(&mut population, oracle);
            population = select_with(
                population,
                params.population,
                params.status,
                demoter.as_mut(),
                params.semantic_dedup,
            );
        }
        (population, budget)
    });
    if let Some(demoter) = demoter {
        budget.demotion = demoter.counts();
    }
    let population = if params.archive {
        pool_archive(
            population,
            &archive.members,
            params.population,
            params.status,
            params.semantic_dedup,
        )
    } else {
        population
    };
    (population, grader.counts(), budget)
}

/// The random-mutation baseline: [`search`] with no selection during the
/// run. Each of G rounds breeds P offspring, the same way, from parents
/// drawn uniformly from the archive, the distinct candidates kept so far
/// (φ first). The offspring pass the same [`filter`], scores and
/// [`drop_valid`], and the new distinct ones join the archive. At the end
/// the archive is regraded once and cut to P by [`select`]. Both searches
/// breed 1 + G × P candidates; how many are scored depends on the filter.
pub fn random_search<B: Backend>(
    phi: &Formula,
    oracle: &mut Oracle<B>,
    counter: &mut Counter,
    invariant: &Formula,
    params: Params,
    spot_limits: Limits,
    rng: &mut Rng,
) -> (Vec<Scored>, GradeCounts, Budget) {
    assert!(params.population >= 1, "the population needs a member");
    let counted = |counts| params.record(|spent| spent.counts = counts);
    let atoms = params.atoms(phi);
    let mut grader = Grader::new(phi);
    let (mut archive, budget) = Counting::run(counter, counted, |counting| {
        let mut archive = score(vec![phi.clone()], phi, oracle, counting);
        // `seen` keeps a key per archive member for the run; the memo lets
        // a child's key share the canonical subtrees of its parents'.
        let mut memo = CanonicalMemo::default();
        let mut seen: HashSet<Formula> = archive
            .iter()
            .map(|s| s.formula.canonical_shared(&mut memo))
            .collect();
        let mut budget = Budget {
            bred: 1,
            scored: 1,
            ..Budget::default()
        };
        let mut holders = archive.iter().filter(|s| s.holds()).count();
        budget.end_generation(holders);
        params.record(|spent| spent.budget = budget.clone());
        for _ in 0..params.generations {
            if budget.stops(false) {
                break;
            }
            let drawn = draw_parents(archive.len(), params.population, rng);
            let parents: Vec<&Scored> = drawn.into_iter().map(|i| &archive[i]).collect();
            let offspring = filter(breed(&parents, &archive, &atoms, &params, rng), phi);
            let (bred, scored) = (parents.len(), offspring.len());
            let offspring = score(offspring, phi, oracle, counting);
            let kept = drop_valid(offspring, invariant, oracle.semantics(), spot_limits);
            if budget.stops(true) {
                break;
            }
            budget.bred += bred;
            budget.scored += scored;
            archive.extend(
                kept.into_iter()
                    .filter(|s| seen.insert(s.formula.canonical_shared(&mut memo)))
                    .inspect(|s| holders += usize::from(s.holds())),
            );
            budget.end_generation(holders);
            params.record(|spent| spent.budget = budget.clone());
        }
        (archive, budget)
    });
    if params.status.graded() {
        grader.rescore(&mut archive, oracle.lassos());
    }
    let population = select(archive, params.population, params.status);
    (population, grader.counts(), budget)
}

/// `n` indices drawn uniformly, with replacement, from `[0, len)`.
fn draw_parents(len: usize, n: usize, rng: &mut Rng) -> Vec<usize> {
    (0..n).map(|_| rng.below(len)).collect()
}

/// One offspring per slot of `parents`. Each starts as its slot's parent,
/// is crossed with a partner drawn uniformly from `partners` at
/// `params.crossover_rate`, mutated at [`MUTATION_RATE`] with monotone
/// share `params.p_monotone` in the direction `params.steering` gives, then
/// simplified. Under `params.mutate_first` the mutation comes first, and
/// [`distinct_partner`] draws the partner; a slot without one is not crossed.
/// Crossover and mutation interleave per slot, so this stays one pass.
fn breed(
    parents: &[&Scored],
    partners: &[Scored],
    atoms: &[Arc<str>],
    params: &Params,
    rng: &mut Rng,
) -> Vec<Formula> {
    let mut offspring = Vec::with_capacity(parents.len());
    for parent in parents {
        let mut child = parent.formula.clone();
        let crossed = !params.mutate_first && rng.chance(params.crossover_rate);
        if crossed {
            let partner = rng.below(partners.len());
            child = crossover(&child, &partners[partner].formula, rng);
        }
        let forced = match params.steering {
            Steering::Coin => None,
            Steering::Weaken => Some(Direction::Weaken),
            Steering::Gated if crossed => None,
            Steering::Gated if parent.holds() => Some(Direction::Strengthen),
            Steering::Gated => Some(Direction::Weaken),
        };
        if rng.chance(MUTATION_RATE) {
            child = mutate(&child, atoms, params.p_monotone, forced, params.rules, rng);
        }
        if params.mutate_first && rng.chance(params.crossover_rate) {
            if let Some(partner) = distinct_partner(&parent.formula, partners, rng) {
                child = crossover(&child, partner, rng);
            }
        }
        offspring.push(child.simplify());
    }
    offspring
}

/// A member of `partners` drawn uniformly from those whose canonical form
/// differs from `parent`'s, or `None`, with no draw, when there is none.
/// Comparing formulas and not slots matters because [`select`] replicates
/// survivors: another slot often holds the same formula. A partner held in
/// several slots keeps a chance per slot, as in the default order, and a
/// parent drawn from outside `partners` needs no index.
fn distinct_partner<'a>(
    parent: &Formula,
    partners: &'a [Scored],
    rng: &mut Rng,
) -> Option<&'a Formula> {
    let own = parent.canonical();
    let others: Vec<&Formula> = (partners.iter().map(|p| &p.formula))
        .filter(|f| f.canonical() != own)
        .collect();
    if others.is_empty() {
        return None;
    }
    Some(others[rng.below(others.len())])
}

/// The filters before scoring, in PEREDUR's order: drop repeats up to
/// [`Formula::canonical`], then anything over `BLOAT_RATIO` times `phi`'s
/// size, then anything `simplify` folds to `true`, the trivial weakening.
/// A dropped candidate costs no oracle call.
pub fn filter(offspring: Vec<Formula>, phi: &Formula) -> Vec<Formula> {
    let cap = BLOAT_RATIO * phi.n_subformulae();
    let mut seen = HashSet::new();
    // The climb passes in every outcome of one formula, which share all but
    // a path of it; the memo keeps their keys from each being a full copy.
    let mut memo = CanonicalMemo::default();
    offspring
        .into_iter()
        .filter(|candidate| seen.insert(candidate.canonical_shared(&mut memo)))
        .filter(|candidate| candidate.n_subformulae() <= cap)
        .filter(|candidate| !matches!(candidate.simplify().node(), Node::True))
        .collect()
}

/// [`filter`] over outcomes that carry their site, keeping the first site
/// of each canonical form.
fn filter_sited<T>(offspring: Vec<(T, Formula)>, phi: &Formula) -> Vec<(T, Formula)> {
    let cap = BLOAT_RATIO * phi.n_subformulae();
    let mut seen = HashSet::new();
    let mut memo = CanonicalMemo::default();
    offspring
        .into_iter()
        .filter(|(_, candidate)| seen.insert(candidate.canonical_shared(&mut memo)))
        .filter(|(_, candidate)| candidate.n_subformulae() <= cap)
        .filter(|(_, candidate)| !matches!(candidate.simplify().node(), Node::True))
        .collect()
}

/// Drops the candidates Spot proves valid modulo the encoding `invariant`
/// (that `invariant -> φ'` is valid, so `invariant & !φ'` is
/// unsatisfiable), in one `ltlfilt` exec, as PEREDUR's vacuity filter asks
/// a solver whether a guarantee is valid. The syntactic check in [`filter`]
/// misses most valid offspring: on the first runs every repair the gate
/// reported was valid, such as `G (ack -> X φ | ack)` and `a W (ψ | !a)`,
/// and a valid candidate holds on every model, so it crowds the front. With
/// no exclusive groups the invariant is `true` and this is plain validity.
/// A candidate with no answer is kept, so the verdict never depends on
/// machine load. Validity is under `semantics`, the model's.
///
/// M satisfies the invariant, so a candidate that fails on M is not valid
/// modulo it, and only the scored candidates that hold go to Spot. On
/// large LTLf formulas validity is the expensive question, and this asks
/// it of fewer formulas; see "Slow implication batches" in
/// `docs/dev/trace-sets.md`.
pub fn drop_valid(
    scored: Vec<Scored>,
    invariant: &Formula,
    semantics: Semantics,
    limits: Limits,
) -> Vec<Scored> {
    let holding: Vec<usize> = (0..scored.len()).filter(|&i| scored[i].holds()).collect();
    let pairs: Vec<(&Formula, &Formula)> = holding
        .iter()
        .map(|&i| (invariant, &scored[i].formula))
        .collect();
    let (proved, _) = implications_each(&pairs, semantics, limits);
    let mut valid = vec![false; scored.len()];
    for (&i, proved) in holding.iter().zip(proved) {
        valid[i] = proved;
    }
    scored
        .into_iter()
        .enumerate()
        .filter(|&(i, _)| !valid[i])
        .map(|(_, s)| s)
        .collect()
}

/// The encoding invariant I of `groups` of mutually exclusive atoms:
/// `G` of `!(a & b)` over every pair within a group, or `true` when there
/// is no pair. A candidate that I implies is trivial on any model whose
/// atoms keep the groups exclusive, such as the values of one SMV variable.
pub fn invariant(groups: &[Vec<Arc<str>>]) -> Formula {
    let exclusions: Vec<Formula> = groups
        .iter()
        .flat_map(|group| {
            group.iter().enumerate().flat_map(move |(i, a)| {
                group[i + 1..].iter().map(move |b| {
                    let both = Formula::binary(BinaryOp::And, Formula::atom(a), Formula::atom(b));
                    Formula::unary(UnaryOp::Not, both)
                })
            })
        })
        .collect();
    match exclusions
        .into_iter()
        .reduce(|l, r| Formula::binary(BinaryOp::And, l, r))
    {
        Some(all) => Formula::unary(UnaryOp::Globally, all),
        None => Formula::tt(),
    }
}

/// PEREDUR's `nsga2-apportion` survivor step: drop repeats up to
/// [`Formula::canonical`], sort by the crowded-comparison order, then keep
/// the best `size` or replicate the distinct ones up to `size`. When
/// `status` ranks feasible candidates first, a candidate that holds is
/// feasible and every other is not, so every holder ranks above every other
/// candidate (see [`nsga2::constrained_dominates`]); otherwise all are
/// feasible. When the pool is cut, [`Status::reserved`] slots go to the
/// best candidates that do not hold, as far as there are any, and the
/// holders fill the rest; a pool short of either kind leaves its slots to
/// the other.
pub fn select(pool: Vec<Scored>, size: usize, status: Status) -> Vec<Scored> {
    select_with(pool, size, status, None, false)
}

/// [`select`], with each distinct holder that `demoter` finds strictly
/// implied by another moved one front down. Under a feasible-first status
/// a demoted holder can share a front number with candidates that fail, and
/// the holders and the rest are still cut apart by [`Scored::holds`].
fn select_with(
    pool: Vec<Scored>,
    size: usize,
    status: Status,
    demoter: Option<&mut Demoter>,
    semantic_dedup: bool,
) -> Vec<Scored> {
    let mut seen = HashSet::new();
    let distinct: Vec<Scored> = pool
        .into_iter()
        .filter(|s| seen.insert(s.formula.canonical()))
        .collect();
    let (distinct, order, ranks) = if semantic_dedup {
        select_semantic(distinct, status, demoter)
    } else {
        let (order, ranks) = crowded(&distinct, status, demoter);
        (distinct, order, ranks)
    };
    if order.len() >= size {
        // Fronts never mix the two kinds, so each kind's part of `order`
        // is its own crowded order.
        let (proved, unproved): (Vec<usize>, Vec<usize>) =
            order.iter().partition(|&&i| distinct[i].holds());
        let reserve = status.reserved(size);
        let kept: Vec<usize> = if reserve == 0 {
            order.into_iter().take(size).collect()
        } else {
            let others = reserve
                .min(unproved.len())
                .max(size.saturating_sub(proved.len()));
            let holders = size - others;
            (proved.into_iter().take(holders))
                .chain(unproved.into_iter().take(others))
                .collect()
        };
        return kept.into_iter().map(|i| distinct[i].clone()).collect();
    }
    let sorted_ranks: Vec<usize> = order.iter().map(|&i| ranks[i]).collect();
    let copies = nsga2::apportion(&sorted_ranks, size);
    order
        .iter()
        .zip(copies)
        .flat_map(|(&i, n)| std::iter::repeat_n(distinct[i].clone(), n))
        .collect()
}

/// The crowded-comparison order of `members` and their fronts, with each
/// holder that `demoter` finds strictly implied by another moved one front
/// down.
fn crowded(
    members: &[Scored],
    status: Status,
    demoter: Option<&mut Demoter>,
) -> (Vec<usize>, Vec<usize>) {
    let objectives: Vec<Vec<f64>> = members.iter().map(|s| s.objectives.clone()).collect();
    let feasible: Vec<bool> = (members.iter())
        .map(|s| !status.feasible_first() || s.holds())
        .collect();
    let demoted = demoter.map_or_else(Vec::new, |d| d.demoted(members));
    nsga2::crowded_order(&objectives, &feasible, &demoted)
}

/// The semantic class of a member: its objectives at every index but
/// [`SIMILARITY`], by bit pattern. Equivalent candidates have equal counts,
/// so they share a class; two that are not equivalent share one only when
/// their counts agree to the last bit.
fn semantic_class(member: &Scored) -> Vec<u64> {
    (member.objectives.iter().enumerate())
        .filter(|&(i, _)| i != SIMILARITY)
        .map(|(_, v)| v.to_bits())
        .collect()
}

/// The order of [`Params::semantic_dedup`], after the removal of
/// overlapping solutions of Nojima et al. (2005): the best member of each
/// [`semantic_class`], the one most similar to φ (the first on a tie), is
/// ranked by the crowded-comparison order among the class bests alone, and
/// the other members follow, in their own crowded order, on fronts below
/// every class best. Returns the members reordered as class bests then the
/// rest, the order as indices into them, and each one's front. Demotion
/// applies to the class bests only.
fn select_semantic(
    distinct: Vec<Scored>,
    status: Status,
    demoter: Option<&mut Demoter>,
) -> (Vec<Scored>, Vec<usize>, Vec<usize>) {
    let mut best: HashMap<Vec<u64>, usize> = HashMap::new();
    for (i, member) in distinct.iter().enumerate() {
        let slot = best.entry(semantic_class(member)).or_insert(i);
        if member.objectives[SIMILARITY] > distinct[*slot].objectives[SIMILARITY] {
            *slot = i;
        }
    }
    let first: HashSet<usize> = best.into_values().collect();
    let mut bests = Vec::with_capacity(first.len());
    let mut rest = Vec::new();
    for (i, member) in distinct.into_iter().enumerate() {
        if first.contains(&i) {
            bests.push(member);
        } else {
            rest.push(member);
        }
    }
    let (mut order, mut ranks) = crowded(&bests, status, demoter);
    let below = ranks.iter().max().map_or(0, |&r| r + 1);
    let (rest_order, rest_ranks) = crowded(&rest, status, None);
    order.extend(rest_order.into_iter().map(|i| i + bests.len()));
    ranks.extend(rest_ranks.into_iter().map(|r| r + below));
    let members = [bests, rest].concat();
    (members, order, ranks)
}

/// A reported repair.
#[derive(Clone, Debug, PartialEq)]
pub struct Repair {
    /// φ', with M ⊨ φ' proved.
    pub formula: Formula,
    /// Whether Spot proves φ ⇒ φ', so that φ' is a weakening of φ. A flag
    /// for the reader, never a reason to drop it.
    pub weakening: bool,
    /// Its syntactic similarity to φ.
    pub similarity: f64,
    /// Its model-counting similarity to φ, the [`SEMANTIC`] objective, so
    /// its strength under [`Objectives::Axes`].
    pub semantic: f64,
    /// Its kept and share against φ ([`Counter::drifts`]), or `None` when
    /// a count failed. The gate's maximality step reads the share.
    pub drift: Option<Drift>,
    /// Where it is vacuous on M. A flag for the reader, never a reason to
    /// drop it.
    pub vacuity: Vacuity,
    /// An equivalent form of `formula` for the reader, from Spot's
    /// simplifier (see [`simplified`]). Nothing else reads it.
    pub simplified: String,
}

/// The subformula occurrences in which a repair is vacuous on M (see
/// [`vacuity`]).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Vacuity {
    /// Each occurrence ψ whose witness M satisfies, in pre-order. Distinct
    /// occurrences with the same text appear once.
    pub subformulae: Vec<Formula>,
    /// Whether the oracle answered `Unknown` for some witness.
    pub unknown: bool,
}

/// What the output gate kept, and why any `ltlfilt` batch gave no answer.
#[derive(Debug, Default)]
pub struct Gate {
    /// The maximal repairs, most similar to φ first.
    pub repairs: Vec<Repair>,
    /// One reason per Spot batch that failed. A failed batch of the first
    /// step or of the maximality step is retried one pair per exec, and a
    /// pair still undecided drops no candidate; a failed simplification
    /// batch leaves every repair unsimplified.
    pub errors: Vec<String>,
    /// What the vacuity flags cost.
    pub vacuity: VacuityCounts,
    /// The implication pairs that the maximality step asked Spot about.
    pub pruning_pairs: usize,
    /// The pairs of that step that a word refuted, with no Spot.
    pub pruning_refuted: usize,
    /// From [`gate_climbed`], what [`gate`] gives for the same population,
    /// recorded just before the climb, with the time the gate had taken.
    pub before_climb: Option<(Box<Gate>, Duration)>,
    /// What the cutoff left undone.
    pub cut: GateCut,
    /// Whether Spot proved φ unsatisfiable. ¬φ is then valid, so the gate
    /// keeps candidates that imply it, as there is no behaviour of φ to
    /// keep.
    pub phi_unsatisfiable: bool,
}

/// What a gate left undone because the time of [`set_cutoff`] came. Every
/// repair of such a gate still has M ⊨ φ' proved.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GateCut {
    /// Whether the first step was cut, so that a repair can be valid modulo
    /// the invariant, imply ¬φ, or be a weakening that is not flagged.
    pub filter: bool,
    /// The pairs of the maximality step that went to Spot in a cut batch, so
    /// that a repair can be dominated by another.
    pub unchecked_pairs: usize,
    /// Whether the vacuity flags or the simplified forms were cut.
    pub flags: bool,
    /// Whether the climb stopped early. Every step it had taken was proved.
    pub climb_stopped: bool,
    /// Whether the maximality step after the climb was cut, so that the
    /// repairs are those from before the climb.
    pub climb_discarded: bool,
}

/// The cost of the gate's vacuity flags.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VacuityCounts {
    /// Witnesses sent to the oracle.
    pub queries: u64,
    /// Witnesses the oracle answered `Unknown`.
    pub unknowns: u64,
}

/// Where `candidate` is vacuous on M (Beer, Ben-David, Eisner and Rodeh;
/// Kupferman and Vardi): each subformula occurrence ψ whose vacuity
/// witness, the candidate with ψ replaced by the constant that makes it
/// stronger, M satisfies. A witness that folds to `true` holds with no
/// query. Every witness is asked; an unknown verdict is counted and shows
/// nothing about its ψ.
pub fn vacuity<B: Backend>(
    candidate: &Formula,
    oracle: &mut Oracle<B>,
    counts: &mut VacuityCounts,
) -> Vacuity {
    let mut found = Vacuity::default();
    for (subformula, witness) in operators::vacuity_witnesses(candidate) {
        let holds = matches!(witness.node(), Node::True) || {
            counts.queries += 1;
            match oracle.check(&witness) {
                Verdict::Holds => true,
                Verdict::Fails(_) => false,
                Verdict::Unknown(_) => {
                    counts.unknowns += 1;
                    found.unknown = true;
                    false
                }
            }
        };
        if holds && !found.subformulae.contains(&subformula) {
            found.subformulae.push(subformula);
        }
    }
    found
}

/// Survivors that [`maximal_set`] takes per batch. One `ltlfilt` exec per
/// survivor cost more than the pairs it saved on the model sets, while
/// every pair at once spent seconds on slow LTLf pairs ("Incremental
/// maximality" in `docs/dev/search.md`).
pub const MAXIMAL_BATCH: usize = 8;

/// Which of `n` candidates are maximal: no other candidate dominates it.
/// Candidate i dominates j when i implies j and either j does not imply i
/// and `shares[i] ≤ shares[j]`, or the two are equivalent and i comes
/// first. So a strictly stronger candidate hides a weaker one only when it
/// drops no more of φ, and the kept set is the front of strength against
/// closeness. A share of `None` (a failed count) compares with nothing.
/// `ask` decides a batch of pairs (i, j), "candidate i implies candidate
/// j", and an undecided pair reads as not implied.
///
/// The set grows [`MAXIMAL_BATCH`] candidates at a time. Each batch is
/// compared with the current maximal set in both directions and with
/// itself, in one call of `ask`, so later batches skip the pairs among
/// candidates that have dropped. The batch then joins in order: a
/// candidate that a member dominates drops, and otherwise it joins and
/// evicts the members it dominates. With exact verdicts, and shares equal
/// on equivalent candidates, dominance is a strict partial order, and the
/// result equals the all-pairs one (`front_exact` in
/// `proofs/Gawain/Front.lean`).
pub fn maximal_set(
    n: usize,
    shares: &[Option<f64>],
    mut ask: impl FnMut(&[(usize, usize)]) -> Vec<bool>,
) -> Vec<bool> {
    let mut members: Vec<usize> = Vec::new();
    let mut start = 0;
    while start < n {
        let batch: Vec<usize> = (start..n.min(start + MAXIMAL_BATCH)).collect();
        start += batch.len();
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for &c in &batch {
            pairs.extend(members.iter().flat_map(|&m| [(m, c), (c, m)]));
            pairs.extend(batch.iter().filter(|&&d| d != c).map(|&d| (d, c)));
        }
        let proved = if pairs.is_empty() {
            Vec::new()
        } else {
            ask(&pairs)
        };
        let implies: HashMap<(usize, usize), bool> = pairs.into_iter().zip(proved).collect();
        let implies = |i: usize, j: usize| implies.get(&(i, j)).copied().unwrap_or(false);
        let dominates = |i: usize, j: usize| {
            implies(i, j)
                && if implies(j, i) {
                    i < j
                } else {
                    matches!((shares[i], shares[j]), (Some(a), Some(b)) if a <= b)
                }
        };
        for c in batch {
            if members.iter().any(|&m| dominates(m, c)) {
                continue;
            }
            members.retain(|&m| !dominates(c, m));
            members.push(c);
        }
    }
    let mut kept = vec![false; n];
    for m in members {
        kept[m] = true;
    }
    kept
}

/// The output gate. From `population`, keeps the distinct candidates that M
/// satisfies, that Spot does not prove valid modulo the encoding
/// `invariant`, and that Spot does not prove to imply ¬`phi` (one batch
/// under `limits`; a pair Spot cannot decide proves nothing, so it keeps
/// its candidate), and flags each that Spot proves `phi` implies
/// ([`Repair::weakening`]). A candidate that implies ¬φ shares no
/// behaviour with φ, so it replaces φ rather than repairing it, unless φ
/// is unsatisfiable ([`Gate::phi_unsatisfiable`]) and has none. Each
/// survivor gets its [`Drift`] from `counter`. Then it keeps only the
/// maximal ones, in one set over weakenings and the rest alike: a
/// candidate is dropped when another survivor is strictly stronger and
/// drops no more of φ, by share ([`maximal_set`], one batch per
/// [`MAXIMAL_BATCH`] survivors under `pruning`, since an undecided pair
/// only keeps a candidate). Of two equivalent survivors the one more
/// similar to φ stays, then the smaller in formula order. "Not proved"
/// never counts as proved. Last, it flags where each repair is
/// [`vacuity`]-vacuous on M, through `oracle`, and gives each its
/// [`simplified`] form, in one more batch under `limits`. Every
/// implication is decided under the oracle's [`Semantics`]. See "The
/// output gate" in `docs/dev/search.md`.
pub fn gate<B: Backend>(
    phi: &Formula,
    population: &[Scored],
    invariant: &Formula,
    oracle: &mut Oracle<B>,
    counter: &mut Counter,
    limits: Limits,
    pruning: Limits,
) -> Gate {
    let mut gate = Gate::default();
    let mut refuter = Refuter::new(atoms(phi, population), oracle.semantics(), true);
    gate.repairs = survivors(
        phi,
        population,
        invariant,
        counter,
        oracle.semantics(),
        limits,
        pruning,
        &mut refuter,
        &mut gate,
    );
    finish(&mut gate, oracle, limits);
    gate
}

/// What the output climb did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClimbCounts {
    /// Strengthenings taken, over every repair.
    pub steps: u64,
    /// Strengthenings sent to the oracle, which are the ones that no word
    /// refuted.
    pub checked: u64,
    /// Implication pairs sent to Spot.
    pub pairs: u64,
    /// Strengthenings that a word of φ ∧ r refuted, with nothing sent to
    /// the oracle or to Spot.
    pub refuted: u64,
    /// Of `pairs`, the pairs r ⇒ r[s ← extreme] that ask whether a site s
    /// of the climbing repair r matters.
    pub site_pairs: u64,
    /// Holding strengthenings shown equivalent to r by their site's pair,
    /// with no pair of their own.
    pub site_skipped: u64,
}

/// The most strengthenings one repair's climb takes. Each step is strict,
/// so this only bounds a climb through a long chain of equivalents that
/// Spot could not decide.
const MAX_CLIMB_STEPS: usize = 32;
/// The holders of one climb step whose implications go to Spot in one
/// exec. A step stops at its first pass, so a small batch checks few
/// candidates past it, and two pairs a holder keep the exec well inside
/// its limit.
const CLIMB_BATCH: usize = 8;

/// [`gate`] with PEREDUR's output climb (`climb_output`) between the two
/// maximality steps. Each maximal repair r climbs: every strengthening
/// [`monotone_outcomes`] lists under `rules`, with each literal over φ's
/// atoms as the added operand, that passes [`filter`] and has not been
/// seen is a candidate. Each candidate c implies r by the rule's
/// soundness. Of the candidates that `oracle` says hold, the ones for which
/// Spot proves φ ∧ r ⇒ c and does not prove r ⇒ c are the strict repairs
/// one step up: c drops only behaviours that φ forbids too, so φ ∧ c ≡
/// φ ∧ r, and for a weakening r, where φ ∧ r ≡ φ, the test is φ ⇒ c
/// ("The output climb" in `docs/dev/search.md`). The one most similar to
/// φ (then the smaller in formula order) becomes r, until no step passes. The candidates are
/// checked in that order and the step stops at the first to pass, so the
/// ones after it are never checked. A strengthening of a
/// repair is valid modulo `invariant` only if the repair is, so no
/// validity check is needed. The tops are scored by `counter` and join the
/// repairs, and the gate's maximality step runs again over both, before
/// the vacuity flags and the simplified forms.
///
/// The repairs as they stood before the climb are kept in
/// [`Gate::before_climb`], finished by the same calls in the same order as
/// in [`gate`], so one run gives the result with the climb and without it.
/// The record costs one batch of simplifications and the vacuity witnesses
/// of the repairs that the climb then hides; the oracle remembers the
/// verdicts for the others.
///
/// Most pairs are decided without Spot, with the same result. Since every
/// step keeps φ ∧ c ≡ φ ∧ r, φ ∧ r is fixed along one climb. A candidate
/// that fails on a word of φ ∧ r is no step, so it meets neither `oracle`
/// nor Spot. The words are random at first, and each pair φ ∧ r ⇒ c that
/// Spot refutes gives more (`oracle::witness`). A word found in one climb
/// serves another wherever it satisfies that climb's φ ∧ r.
/// The holders left go to Spot as r ⇒ c first: c implies r, so a proof
/// means c ≡ r and ends there, and that pair is the cheaper, without φ.
/// Only the rest ask φ ∧ r ⇒ c. A word only refutes, so every pass is
/// still proved by Spot. Before the r ⇒ c pairs, each site s that a
/// holder rewrites asks once a step whether r ⇒ r[s ← extreme], where the
/// extreme is ⊥ at a positive site and ⊤ at a negative one
/// ([`site_extremes`]). Every candidate c at s has r[s ← extreme] ⇒ c ⇒ r,
/// by monotonicity and the rule's soundness, so a proof shows c ≡ r for
/// all of them with one pair. On the large trace repairs almost every
/// holder is such an equivalent, at a site the repair ignores. See "The
/// output climb" in `docs/dev/search.md`.
#[allow(clippy::too_many_arguments)]
pub fn gate_climbed<B: Backend>(
    phi: &Formula,
    population: &[Scored],
    invariant: &Formula,
    oracle: &mut Oracle<B>,
    counter: &mut Counter,
    rules: RuleSet,
    limits: Limits,
    pruning: Limits,
) -> (Gate, ClimbCounts) {
    gate_climbed_with(
        phi, population, invariant, oracle, counter, rules, limits, pruning, true,
    )
}

/// [`gate_climbed`], with the words, the site pairs and the r ⇒ c-first
/// order off when `witnesses` is false, which is the plain path the tests
/// compare against.
///
/// Under a cutoff the climb may take half of the time left, which keeps the
/// other half for the maximality step that follows it. Past that it takes no
/// step, since r ⇒ c left undecided would read as strict.
#[allow(clippy::too_many_arguments)]
fn gate_climbed_with<B: Backend>(
    phi: &Formula,
    population: &[Scored],
    invariant: &Formula,
    oracle: &mut Oracle<B>,
    counter: &mut Counter,
    rules: RuleSet,
    limits: Limits,
    pruning: Limits,
    witnesses: bool,
) -> (Gate, ClimbCounts) {
    let started = Instant::now();
    let mut gate = Gate::default();
    let semantics = oracle.semantics();
    // Every atom a candidate can hold: φ's, which the literals add, and
    // the population's.
    let mut refuter = Refuter::new(atoms(phi, population), semantics, witnesses);
    let repairs = survivors(
        phi,
        population,
        invariant,
        counter,
        semantics,
        limits,
        pruning,
        &mut refuter,
        &mut gate,
    );
    let mut before = Gate {
        repairs: repairs.clone(),
        errors: gate.errors.clone(),
        pruning_pairs: gate.pruning_pairs,
        pruning_refuted: gate.pruning_refuted,
        cut: gate.cut,
        phi_unsatisfiable: gate.phi_unsatisfiable,
        ..Gate::default()
    };
    finish(&mut before, oracle, limits);
    let end = cutoff();
    set_cutoff(end.map(|at| {
        let now = Instant::now();
        now + at.saturating_duration_since(now) / 2
    }));
    gate.before_climb = Some((Box::new(before), started.elapsed()));
    let literals: Vec<Formula> = phi
        .atoms()
        .into_iter()
        .flat_map(|a| {
            let atom = Formula::atom(&a);
            [atom.clone(), Formula::unary(UnaryOp::Not, atom)]
        })
        .collect();
    // `seen` lives for the whole climb and takes every outcome of every
    // step, checked or not, so it holds digests of the canonical forms and
    // no trees. A digest collision only skips a candidate. The memo lasts
    // one step: its keys hold the step's outcomes alive, and the outcomes
    // of one step share all but a path with `current`, so that is where it
    // saves. A memo for the whole climb grew past 8 GB on the Nim traces.
    let mut seen: HashSet<(u64, usize)> = population
        .iter()
        .map(|s| s.formula.canonical().digest())
        .collect();
    let mut counts = ClimbCounts::default();
    let mut tops: Vec<Formula> = Vec::new();
    for repair in &repairs {
        let mut current = repair.formula.clone();
        let both = Formula::binary(BinaryOp::And, phi.clone(), current.clone());
        // The stored words of φ ∧ r, which stays fixed along this climb.
        let mut words: Vec<Packed> = refuter.satisfying(&both);
        for _ in 0..MAX_CLIMB_STEPS {
            let mut memo = CanonicalMemo::default();
            let outcomes: Vec<(usize, Formula)> = literals
                .iter()
                .flat_map(|l| monotone_outcomes_sited(&current, Direction::Strengthen, rules, l))
                .map(|(site, c)| (site, c.simplify()))
                .collect();
            let mut fresh: Vec<(f64, usize, Formula)> = filter_sited(outcomes, phi)
                .into_iter()
                .filter(|(_, c)| seen.insert(c.canonical_shared(&mut memo).digest()))
                .map(|(site, c)| (c.syntactic_similarity(phi), site, c))
                .collect();
            // Most similar first, then the smaller, so the first one to pass
            // is the step. Spot sees the holders a few at a time, which
            // keeps each exec small and stops at that first pass.
            fresh.sort_by(|(sa, _, a), (sb, _, b)| sb.total_cmp(sa).then_with(|| a.cmp(b)));
            // r[s ← extreme] per site s, built at the first batch that
            // needs it, and whether Spot proved r ⇒ r[s ← extreme], per
            // site asked this step.
            let mut extremes: Option<Vec<Option<Formula>>> = None;
            let mut ignored: HashMap<usize, bool> = HashMap::new();
            let mut best = None;
            let mut holding: Vec<(usize, &Formula)> = Vec::new();
            for (i, (_, site, c)) in fresh.iter().enumerate() {
                if past_cutoff() {
                    gate.cut.climb_stopped = true;
                    break;
                }
                // Whether c holds or not, a word of φ ∧ r that it fails on
                // shows it is no step, so no model checking is needed.
                if refuter.refutes(&words, c) {
                    counts.refuted += 1;
                } else {
                    counts.checked += 1;
                    if matches!(oracle.check(c), Verdict::Holds) {
                        holding.push((*site, c));
                    }
                }
                if holding.is_empty() || holding.len() < CLIMB_BATCH && i + 1 < fresh.len() {
                    continue;
                }
                best = if witnesses {
                    let mut ask = Asker {
                        refuter: &mut refuter,
                        limits,
                        counts: &mut counts,
                        errors: &mut gate.errors,
                    };
                    // A holder c at a site s lies between r[s ← extreme]
                    // and r, so a proof of r ⇒ r[s ← extreme] proves r ⇒ c
                    // and c ≡ r: one pair a site, asked once a step,
                    // settles every holder there. A site pair that is not
                    // proved, or fails, leaves its holders to their own
                    // pairs below, so the step is the same.
                    let extremes = extremes
                        .get_or_insert_with(|| site_extremes(&current, Direction::Strengthen));
                    let mut sites: Vec<usize> = (holding.iter())
                        .map(|&(s, _)| s)
                        .filter(|s| !ignored.contains_key(s) && extremes[*s].is_some())
                        .collect();
                    sites.sort_unstable();
                    sites.dedup();
                    let pairs: Vec<(&Formula, &Formula)> = (sites.iter())
                        .filter_map(|&s| extremes[s].as_ref().map(|e| (&current, e)))
                        .collect();
                    ask.counts.site_pairs += pairs.len() as u64;
                    let (proved, _) = ask.pairs(&pairs, false);
                    ignored.extend(sites.iter().copied().zip(proved));
                    let open: Vec<&Formula> = (holding.iter())
                        .filter(|(s, _)| !ignored.get(s).copied().unwrap_or(false))
                        .map(|&(_, c)| c)
                        .collect();
                    ask.counts.site_skipped += (holding.len() - open.len()) as u64;
                    // r ⇒ c proved means c ≡ r, which is no step.
                    let pairs: Vec<(&Formula, &Formula)> =
                        open.iter().map(|&c| (&current, c)).collect();
                    let (equivalent, _) = ask.pairs(&pairs, false);
                    let strict: Vec<&Formula> = (open.iter().zip(&equivalent))
                        .filter(|(_, &e)| !e)
                        .map(|(&c, _)| c)
                        .collect();
                    let pairs: Vec<(&Formula, &Formula)> =
                        strict.iter().map(|&c| (&both, c)).collect();
                    let (proved, new) = ask.pairs(&pairs, true);
                    words.extend(new);
                    (strict.iter().zip(&proved))
                        .find(|(_, &p)| p)
                        .map(|(&c, _)| c.clone())
                } else {
                    let pairs: Vec<(&Formula, &Formula)> = holding
                        .iter()
                        .flat_map(|&(_, c)| [(&both, c), (&current, c)])
                        .collect();
                    counts.pairs += pairs.len() as u64;
                    let (proved, error) = implications_each(&pairs, semantics, limits);
                    gate.errors.extend(error);
                    holding
                        .iter()
                        .zip(proved.chunks(2))
                        .find(|(_, proved)| proved[0] && !proved[1])
                        .map(|(&(_, c), _)| c.clone())
                };
                if past_cutoff() {
                    best = None;
                    gate.cut.climb_stopped = true;
                }
                if best.is_some() || gate.cut.climb_stopped {
                    break;
                }
                holding.clear();
            }
            match best {
                Some(c) => {
                    current = c;
                    counts.steps += 1;
                }
                None => break,
            }
        }
        if current != repair.formula && !tops.contains(&current) {
            tops.push(current);
        }
        if gate.cut.climb_stopped {
            break;
        }
    }
    set_cutoff(end);
    let mut pool: Vec<Scored> = repairs
        .iter()
        .map(|r| Scored {
            formula: r.formula.clone(),
            objectives: vec![1.0, r.similarity, r.semantic],
        })
        .collect();
    pool.extend(Counting::run(
        counter,
        |_| {},
        |counting| score(tops, phi, oracle, counting),
    ));
    let cut = std::mem::take(&mut gate.cut);
    gate.repairs = survivors(
        phi,
        &pool,
        invariant,
        counter,
        semantics,
        limits,
        pruning,
        &mut refuter,
        &mut gate,
    );
    let discarded = gate.cut.filter || gate.cut.unchecked_pairs > 0;
    if discarded {
        gate.repairs = repairs;
        gate.cut = cut;
    }
    gate.cut.climb_stopped = cut.climb_stopped;
    gate.cut.climb_discarded = discarded;
    finish(&mut gate, oracle, limits);
    (gate, counts)
}

/// The climb's Spot calls.
struct Asker<'a> {
    refuter: &'a mut Refuter,
    limits: Limits,
    counts: &'a mut ClimbCounts,
    errors: &'a mut Vec<String>,
}

impl Asker<'_> {
    /// [`Refuter::ask`], with its pairs counted and its errors kept.
    fn pairs(&mut self, pairs: &[(&Formula, &Formula)], witness: bool) -> (Vec<bool>, Vec<Packed>) {
        self.counts.pairs += pairs.len() as u64;
        let (proved, found, error) = self.refuter.ask(pairs, witness, self.limits);
        self.errors.extend(error);
        (proved, found)
    }
}

/// The atoms of `phi` and of every candidate that holds.
fn atoms(phi: &Formula, population: &[Scored]) -> BTreeSet<Arc<str>> {
    let mut atoms = phi.atoms();
    for scored in population.iter().filter(|s| s.holds()) {
        atoms.extend(scored.formula.atoms());
    }
    atoms
}

/// The gate's two Spot steps: the distinct holders of `population` that
/// are not valid modulo `invariant` and do not imply ¬`phi`, each flagged
/// with whether `phi` implies it and given its drift from `counter`, then
/// the maximal ones among them, most similar to φ first. Batch errors and
/// the maximality pairs go to `gate`. `refuter` decides the maximality pairs
/// that a word refutes.
#[allow(clippy::too_many_arguments)]
fn survivors(
    phi: &Formula,
    population: &[Scored],
    invariant: &Formula,
    counter: &mut Counter,
    semantics: Semantics,
    limits: Limits,
    pruning: Limits,
    refuter: &mut Refuter,
    gate: &mut Gate,
) -> Vec<Repair> {
    let mut seen = HashSet::new();
    let holding: Vec<&Scored> = population
        .iter()
        .filter(|s| s.holds() && seen.insert(s.formula.canonical()))
        .collect();
    // Pair 3k asks whether φ implies candidate k, for its flag, pair 3k + 1
    // whether candidate k is valid modulo the invariant, which the search's
    // filter may have let through on a failed batch, and pair 3k + 2
    // whether candidate k implies ¬φ, so that φ ∧ φ'k is unsatisfiable. The
    // last pair asks whether φ implies false, so that the third is moot.
    let not_phi = Formula::unary(UnaryOp::Not, phi.clone());
    let ff = Formula::ff();
    let mut pairs: Vec<(&Formula, &Formula)> = holding
        .iter()
        .flat_map(|s| {
            [
                (phi, &s.formula),
                (invariant, &s.formula),
                (&s.formula, &not_phi),
            ]
        })
        .collect();
    pairs.push((phi, &ff));
    let calls = cut_calls();
    let (mut proved, error) = implications_each(&pairs, semantics, limits);
    gate.cut.filter = cut_calls() > calls;
    gate.errors.extend(error);
    gate.phi_unsatisfiable = proved.pop() == Some(true);
    let unsatisfiable = gate.phi_unsatisfiable;
    let mut candidates: Vec<Repair> = holding
        .iter()
        .zip(proved.chunks(3))
        .filter(|(_, proved)| !proved[1] && (unsatisfiable || !proved[2]))
        .map(|(s, proved)| Repair {
            formula: s.formula.clone(),
            weakening: proved[0],
            similarity: s.objectives[SIMILARITY],
            semantic: s.objectives[SEMANTIC],
            drift: None,
            vacuity: Vacuity::default(),
            simplified: String::new(),
        })
        .collect();
    let formulas: Vec<Formula> = candidates.iter().map(|r| r.formula.clone()).collect();
    for (repair, drift) in candidates.iter_mut().zip(counter.drifts(&formulas)) {
        repair.drift = drift;
    }
    candidates.sort_by(|a, b| {
        b.similarity
            .total_cmp(&a.similarity)
            .then_with(|| a.formula.cmp(&b.formula))
    });
    let shares: Vec<Option<f64>> = candidates
        .iter()
        .map(|r| r.drift.map(|d| d.share))
        .collect();
    let formulas: Vec<Formula> = candidates.iter().map(|r| r.formula.clone()).collect();
    let mut prints = Prints::new(&formulas, refuter);
    let kept = maximal_set(candidates.len(), &shares, |pairs| {
        let calls = cut_calls();
        let (proved, asked, error) = prints.ask(pairs, refuter, pruning);
        if cut_calls() > calls {
            gate.cut.unchecked_pairs += asked;
        }
        gate.pruning_pairs += asked;
        gate.pruning_refuted += pairs.len() - asked;
        gate.errors.extend(error);
        proved
    });
    candidates
        .into_iter()
        .zip(kept)
        .filter(|(_, kept)| *kept)
        .map(|(repair, _)| repair)
        .collect()
}

/// The gate's last steps on its `gate.repairs`: the [`vacuity`] flags
/// through `oracle`, then the [`simplified`] forms in one batch under
/// `limits`.
fn finish<B: Backend>(gate: &mut Gate, oracle: &mut Oracle<B>, limits: Limits) {
    let semantics = oracle.semantics();
    let calls = cut_calls();
    for repair in &mut gate.repairs {
        repair.vacuity = vacuity(&repair.formula, oracle, &mut gate.vacuity);
    }
    // Spot's rewrite keeps equivalence over infinite words only, so under
    // LTLf every repair stands as it is.
    let formulas: Vec<&Formula> = gate.repairs.iter().map(|r| &r.formula).collect();
    let texts = match semantics {
        Semantics::Infinite => simplifications(&formulas, limits).unwrap_or_else(|error| {
            gate.errors.push(error);
            Vec::new()
        }),
        Semantics::Finite => Vec::new(),
    };
    for (i, repair) in gate.repairs.iter_mut().enumerate() {
        repair.simplified = simplified(&repair.formula, texts.get(i).map(String::as_str));
    }
    gate.cut.flags = cut_calls() > calls;
}

/// How a repair reads once simplified, from `spot`, Spot's text for it.
/// Text that parses is printed as the rest of the output prints formulas,
/// but only when it has fewer nodes, since Spot also spells `a -> b` as the
/// larger `!a | b`; text that does not parse is kept as Spot wrote it. With
/// no shorter text the repair is its own simplified form.
pub fn simplified(formula: &Formula, spot: Option<&str>) -> String {
    match spot.map(|text| (text, text.parse::<Formula>())) {
        Some((_, Ok(shorter))) if shorter.n_subformulae() < formula.n_subformulae() => {
            shorter.to_string()
        }
        Some((text, Err(_))) => text.to_owned(),
        _ => formula.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ltl::tests::f;
    use crate::oracle::{Lasso, Valuation, Words};

    #[test]
    fn the_ltlf_climb_with_words_reports_the_plain_climbs_repairs() {
        // b holds everywhere and a and c vary, so φ = G a & G b fails,
        // and weakenings of φ such as F b climb back towards G b.
        climbs_agree(
            "ltlf2dfa",
            Semantics::Finite,
            "semantics finite\natoms a b c\n\
             + 110 011 111 010 111\n\
             + 011 111 110 011\n\
             + 111 010 110\n",
        );
    }

    #[test]
    fn the_ltl_climb_with_words_reports_the_plain_climbs_repairs() {
        climbs_agree(
            "ltl2tgba",
            Semantics::Infinite,
            "semantics infinite\natoms a b c\n\
             + 110 011 | 111 010 111\n\
             + 011 | 111 110 011\n\
             + | 111 010 110\n",
        );
    }

    /// Climbs towards G b on `traces` with the words and without, and
    /// checks that the repairs and the steps are the same.
    fn climbs_agree(tool: &str, semantics: Semantics, traces: &str) {
        let found = std::process::Command::new(tool).arg("--version").output();
        if found.is_err() {
            eprintln!("skipping the {semantics:?} climb test: {tool} not on PATH");
            return;
        }
        let limits = Limits {
            timeout: std::time::Duration::from_secs(60),
            memory_bytes: 1 << 31,
        };
        let phi = f("G a & G b");
        let population: Vec<Scored> = ["F b", "F (a & b)", "G b | F !a", "a U b"]
            .into_iter()
            .map(|text| {
                let formula = f(text);
                let similarity = formula.syntactic_similarity(&phi);
                Scored {
                    formula,
                    objectives: vec![1.0, similarity, similarity],
                }
            })
            .collect();
        let run = |witnesses: bool| {
            let set = crate::oracle::traces::TraceSet::parse(traces).unwrap();
            let mut oracle = Oracle::new(set, Words::sample(["a", "b", "c"], 1), limits);
            let mut counter = Counter::new(&phi, semantics, limits);
            let (gate, counts) = gate_climbed_with(
                &phi,
                &population,
                &Formula::tt(),
                &mut oracle,
                &mut counter,
                RuleSet::Peredur,
                limits,
                limits,
                witnesses,
            );
            assert!(gate.errors.is_empty(), "{:?}", gate.errors);
            let repairs: Vec<Formula> = gate.repairs.iter().map(|r| r.formula.clone()).collect();
            (repairs, counts)
        };
        let (plain, plain_counts) = run(false);
        let (tiered, counts) = run(true);
        assert_eq!(tiered, plain);
        assert_eq!(counts.steps, plain_counts.steps);
        assert!(counts.steps >= 1, "{counts:?}");
        assert_eq!(plain_counts.refuted, 0);
        assert!(counts.refuted >= 1, "{counts:?}");
        assert!(counts.checked < plain_counts.checked, "{counts:?}");
        // The site pairs are overhead on formulas this small; the pairs
        // a candidate asks for itself are fewer.
        assert!(
            counts.pairs - counts.site_pairs < plain_counts.pairs,
            "{counts:?} {plain_counts:?}"
        );
    }

    #[test]
    fn a_holder_at_a_site_the_repair_ignores_sends_no_pair_of_its_own() {
        let found = std::process::Command::new("ltlf2dfa")
            .arg("--version")
            .output()
            .is_ok();
        if !found {
            eprintln!("skipping the LTLf site test: ltlf2dfa not on PATH");
            return;
        }
        let limits = Limits {
            timeout: std::time::Duration::from_secs(60),
            memory_bytes: 1 << 31,
        };
        let traces = "semantics finite\natoms a b c\n\
                      + 110 011 111 010 111\n\
                      + 011 111 110 011\n\
                      + 111 010 110\n";
        let phi = f("G a & G b");
        // `F b & G c` is a site that `F b | (F b & G c)` ignores: with it
        // false the formula is still F b. Every strengthening there is an
        // equivalent that one site pair settles.
        let formula = f("F b | (F b & G c)");
        let similarity = formula.syntactic_similarity(&phi);
        let population = vec![Scored {
            formula,
            objectives: vec![1.0, similarity, similarity],
        }];
        let run = |witnesses: bool| {
            let set = crate::oracle::traces::TraceSet::parse(traces).unwrap();
            let mut oracle = Oracle::new(set, Words::sample(["a", "b", "c"], 1), limits);
            let mut counter = Counter::new(&phi, Semantics::Finite, limits);
            let (gate, counts) = gate_climbed_with(
                &phi,
                &population,
                &Formula::tt(),
                &mut oracle,
                &mut counter,
                RuleSet::Peredur,
                limits,
                limits,
                witnesses,
            );
            assert!(gate.errors.is_empty(), "{:?}", gate.errors);
            let repairs: Vec<Formula> = gate.repairs.iter().map(|r| r.formula.clone()).collect();
            (repairs, counts)
        };
        let (plain, plain_counts) = run(false);
        let (tiered, counts) = run(true);
        assert_eq!(tiered, plain);
        assert_eq!(counts.steps, plain_counts.steps);
        assert!(counts.site_pairs >= 1, "{counts:?}");
        assert!(counts.site_skipped >= 1, "{counts:?}");
        assert_eq!(plain_counts.site_pairs, 0);
    }

    #[test]
    fn the_incremental_maximal_set_matches_every_pair() {
        // Candidate i stands for the set of words sets[i], so i implies j
        // when sets[i] ⊆ sets[j]. Few bits make ties and chains common.
        // Each set has one share, so equivalent candidates share it, and
        // shares are drawn freely otherwise, a few of them failed counts.
        for seed in 0..1000 {
            let mut rng = Rng::new(seed);
            let n = rng.below(30);
            let table: Vec<Option<f64>> = (0..16)
                .map(|_| match rng.below(5) {
                    0 => None,
                    k => Some(k as f64 / 4.0),
                })
                .collect();
            let sets: Vec<u32> = (0..n).map(|_| rng.below(16) as u32).collect();
            let shares: Vec<Option<f64>> = sets.iter().map(|&s| table[s as usize]).collect();
            let implies = |i: usize, j: usize| sets[i] & !sets[j] == 0;
            let closer =
                |i: usize, j: usize| matches!((shares[i], shares[j]), (Some(a), Some(b)) if a <= b);
            let dominates = |i: usize, j: usize| {
                i != j
                    && implies(i, j)
                    && (implies(j, i) && i < j || !implies(j, i) && closer(i, j))
            };
            let every_pair: Vec<bool> = (0..n).map(|j| !(0..n).any(|i| dominates(i, j))).collect();
            let (mut asked, mut calls) = (0, 0);
            let kept = maximal_set(n, &shares, |pairs| {
                asked += pairs.len();
                calls += 1;
                pairs.iter().map(|&(i, j)| implies(i, j)).collect()
            });
            assert_eq!(kept, every_pair, "seed {seed}, sets {sets:?}, {shares:?}");
            assert!(
                asked <= n.saturating_sub(1) * n,
                "seed {seed}: {asked} pairs"
            );
        }
    }

    #[test]
    fn a_stronger_repair_hides_a_weaker_one_only_at_no_greater_share() {
        // 0 ⇒ 1 strictly, and 2 is equivalent to 1.
        let implies = |i: usize, j: usize| i == j || i == 0 || i + j == 3;
        let kept = |shares: &[Option<f64>]| {
            maximal_set(3, shares, |pairs| {
                pairs.iter().map(|&(i, j)| implies(i, j)).collect()
            })
        };
        // Equal share: the stronger one evicts both equivalents.
        assert_eq!(kept(&[Some(0.1); 3]), [true, false, false]);
        // A lower share: still evicted.
        assert_eq!(
            kept(&[Some(0.1), Some(0.2), Some(0.2)]),
            [true, false, false]
        );
        // The stronger one drops more of φ, so the closer one stays, and of
        // the two equivalents the first.
        assert_eq!(
            kept(&[Some(0.3), Some(0.2), Some(0.2)]),
            [true, true, false]
        );
        // A failed count compares with nothing, but equivalents still tie.
        assert_eq!(kept(&[None, Some(0.2), None]), [true, true, false]);
    }

    /// A model whose only run alternates `x` and `y` forever, so `x & y`
    /// never holds, as two values of one state variable never do.
    struct Alternating;

    impl Backend for Alternating {
        fn check(&mut self, formula: &Formula) -> Verdict {
            let at = |name: &str| -> Valuation { [Arc::from(name)].into_iter().collect() };
            let run = Lasso::new(vec![], vec![at("x"), at("y")]).unwrap();
            if run.satisfies(formula) {
                Verdict::Holds
            } else {
                Verdict::Fails(run)
            }
        }
    }

    #[test]
    fn an_antecedent_unsatisfiable_on_the_model_is_vacuous() {
        let limits = Limits {
            timeout: std::time::Duration::from_secs(10),
            memory_bytes: 1 << 30,
        };
        let mut oracle = Oracle::new(Alternating, Words::sample(["x", "y", "z"], 3), limits);
        let mut counts = VacuityCounts::default();
        let candidate = f("G (x & y -> X z)");
        assert_eq!(oracle.check(&candidate), Verdict::Holds);
        // G X z, G (y -> X z) and G (x -> X z) fail; G !(x & y), the
        // witness for both X z and z, holds.
        let found = vacuity(&candidate, &mut oracle, &mut counts);
        assert_eq!(found.subformulae, [f("X z"), f("z")]);
        assert!(!found.unknown);
        assert_eq!(counts.queries, 5);
        // The control holds on the run and every witness fails.
        let control = f("G (x -> X y)");
        assert_eq!(oracle.check(&control), Verdict::Holds);
        assert_eq!(
            vacuity(&control, &mut oracle, &mut counts),
            Vacuity::default()
        );
        assert_eq!(counts.unknowns, 0);
    }

    #[test]
    fn a_simplified_repair_is_shorter_and_in_gawain_syntax() {
        let repair = f("G (a -> !a)");
        assert_eq!(simplified(&repair, None), repair.to_string());
        assert_eq!(simplified(&repair, Some("G!a")), f("G !a").to_string());
        let implication = f("G (a -> b)");
        assert_eq!(
            simplified(&implication, Some("G(!a | b)")),
            implication.to_string()
        );
        assert_eq!(simplified(&repair, Some("G {a}")), "G {a}");
    }

    #[test]
    fn the_invariant_excludes_pairs_within_each_group() {
        let group = |names: &[&str]| names.iter().map(|&n| Arc::from(n)).collect::<Vec<_>>();
        assert_eq!(invariant(&[]), Formula::tt());
        assert_eq!(invariant(&[group(&["a"])]), Formula::tt());
        assert_eq!(
            invariant(&[group(&["a", "b", "c"]), group(&["p", "q"])]),
            f("G (!(a & b) & !(a & c) & !(b & c) & !(p & q))")
        );
    }

    fn scored(text: &str, status: f64, similarity: f64) -> Scored {
        Scored {
            formula: f(text),
            objectives: vec![status, similarity, similarity],
        }
    }

    #[test]
    fn filter_drops_repeats_bloat_and_tautologies() {
        let phi = f("G (a -> X b)"); // size 5, cap 10
        let kept = filter(
            vec![
                f("G (a -> F b)"),
                f("G (a -> F b)"),
                f("G (!!a -> F b)"),
                f("G (a -> X b) | (a & b & F G (a | b))"),
                f("G (a | !a)"),
                f("a -> a"),
                f("G a"),
            ],
            &phi,
        );
        assert_eq!(kept, [f("G (a -> F b)"), f("G a")]);
    }

    #[test]
    fn select_replicates_distinct_survivors_by_rank() {
        let pool = vec![
            scored("a", 0.0, 1.0),
            scored("b", 1.0, 0.2),
            scored("!!a", 0.0, 1.0),
            scored("c", 0.0, 0.1),
        ];
        let next = select(pool, 7, Status::Binary);
        let names: Vec<String> = next.iter().map(|s| s.formula.to_string()).collect();
        // Front 0 is {a, b} (the repeat !!a is dropped), front 1 is {c}.
        // Spare 4 by weights 1, 1, 1/2: 1.6, 1.6, 0.8.
        assert_eq!(names, ["a", "a", "a", "b", "b", "c", "c"]);
    }

    #[test]
    fn select_truncates_a_large_pool_in_crowded_order() {
        let pool = vec![
            scored("a", 0.0, 0.5),
            scored("b", 1.0, 0.2),
            scored("c", 0.0, 0.9),
        ];
        let next = select(pool, 2, Status::Binary);
        let names: Vec<String> = next.iter().map(|s| s.formula.to_string()).collect();
        assert_eq!(names, ["b", "c"]);
    }

    #[test]
    fn feasible_first_selection_keeps_holders_over_graded_failures() {
        // Graded failures at 0.5 and 0.8 are not dominated by the holder b
        // under plain NSGA-II, so they take the two slots ahead of it.
        let pool = || {
            vec![
                scored("a", 0.5, 0.9),
                scored("b", 1.0, 0.2),
                scored("c", 0.8, 0.6),
                scored("d", 1.0, 0.1),
            ]
        };
        let names = |next: Vec<Scored>| -> Vec<String> {
            next.iter().map(|s| s.formula.to_string()).collect()
        };
        assert_eq!(names(select(pool(), 2, Status::Binary)), ["a", "b"]);
        assert_eq!(names(select(pool(), 2, Status::GradedFeasible)), ["b", "d"]);
        assert_eq!(
            names(select(pool(), 3, Status::GradedFeasible)),
            ["b", "d", "a"]
        );
    }

    #[test]
    fn a_reserve_keeps_failures_beside_the_holders() {
        // Four holders and three failures; φ is the failure with both
        // similarities at 1.
        let pool = || {
            vec![
                scored("h1", 1.0, 0.4),
                scored("h2", 1.0, 0.3),
                scored("h3", 1.0, 0.2),
                scored("h4", 1.0, 0.1),
                scored("phi", 0.0, 1.0),
                scored("c", 0.5, 0.8),
                scored("e", 0.2, 0.5),
            ]
        };
        let names = |next: Vec<Scored>| -> Vec<String> {
            next.iter().map(|s| s.formula.to_string()).collect()
        };
        // Without a reserve the holders take every slot.
        assert_eq!(
            names(select(pool(), 4, Status::GradedFeasible)),
            ["h1", "h2", "h3", "h4"]
        );
        // ⌈4 / 2⌉ = 2 slots go to the failures on their own front 0, φ and
        // c; e is dominated by c.
        assert_eq!(
            names(select(pool(), 4, Status::GradedReserve(2))),
            ["h1", "h2", "phi", "c"]
        );
        // ⌈6 / 4⌉ = 2, so four holders.
        assert_eq!(
            names(select(pool(), 6, Status::GradedReserve(4))),
            ["h1", "h2", "h3", "h4", "phi", "c"]
        );
    }

    #[test]
    fn a_short_kind_leaves_its_slots_to_the_other() {
        let names = |next: Vec<Scored>| -> Vec<String> {
            next.iter().map(|s| s.formula.to_string()).collect()
        };
        // One failure for a reserve of two: the holders take the spare slot.
        let few_failures = vec![
            scored("h1", 1.0, 0.4),
            scored("h2", 1.0, 0.3),
            scored("h3", 1.0, 0.2),
            scored("h4", 1.0, 0.1),
            scored("phi", 0.0, 1.0),
        ];
        assert_eq!(
            names(select(few_failures, 4, Status::GradedReserve(2))),
            ["h1", "h2", "h3", "phi"]
        );
        // One holder for a reserve of one in four: the failures take three.
        let few_holders = vec![
            scored("h1", 1.0, 0.4),
            scored("phi", 0.0, 1.0),
            scored("c", 0.5, 0.8),
            scored("d", 0.8, 0.3),
            scored("e", 0.2, 0.5),
        ];
        assert_eq!(
            names(select(few_holders, 4, Status::GradedReserve(4))),
            ["h1", "phi", "d", "c"]
        );
    }

    #[test]
    fn parents_are_drawn_uniformly_and_reproducibly() {
        let mut rng = Rng::new(5);
        let drawn = draw_parents(6, 60_000, &mut rng);
        let mut seen = [0usize; 6];
        for &i in &drawn {
            seen[i] += 1;
        }
        // 10,000 expected each; the standard deviation is about 91.
        assert!(
            seen.iter().all(|&n| (9_500..10_500).contains(&n)),
            "{seen:?}"
        );
        assert_eq!(drawn, draw_parents(6, 60_000, &mut Rng::new(5)));
        assert_eq!(draw_parents(1, 3, &mut rng), [0, 0, 0]);
    }

    #[test]
    fn breeding_spends_one_candidate_per_slot() {
        // A round of either search breeds one offspring per parent, so G
        // rounds of P and φ give 1 + G × P bred candidates.
        let atoms: Vec<Arc<str>> = ["a", "b"].into_iter().map(Arc::from).collect();
        let archive = vec![scored("G (a -> X b)", 0.0, 1.0), scored("F b", 1.0, 0.2)];
        let mut rng = Rng::new(3);
        for population in [1, 4, 9] {
            let drawn = draw_parents(archive.len(), population, &mut rng);
            let parents: Vec<&Scored> = drawn.iter().map(|&i| &archive[i]).collect();
            let offspring = breed(&parents, &archive, &atoms, &Params::new(1, 1), &mut rng);
            assert_eq!(offspring.len(), population);
            assert!(filter(offspring, &archive[0].formula).len() <= population);
        }
    }

    #[test]
    fn crossover_rate_zero_never_crosses() {
        // At rate 0 the crossover draw always fails and takes no partner
        // or graft draws, so breeding is the parent's mutation alone: the
        // same stream as mutating each parent in turn after one chance draw.
        let atoms: Vec<Arc<str>> = ["a", "b"].into_iter().map(Arc::from).collect();
        let archive = vec![scored("G (a -> X b)", 0.0, 1.0), scored("F b", 1.0, 0.2)];
        let parents: Vec<&Scored> = vec![&archive[0], &archive[1], &archive[0]];
        let params = Params {
            crossover_rate: 0.0,
            ..Params::new(1, 3)
        };
        for seed in 0..50 {
            let bred = breed(&parents, &archive, &atoms, &params, &mut Rng::new(seed));
            let mut rng = Rng::new(seed);
            let mutated: Vec<Formula> = parents
                .iter()
                .map(|p| {
                    assert!(!rng.chance(0.0));
                    assert!(rng.chance(MUTATION_RATE));
                    mutate(
                        &p.formula,
                        &atoms,
                        params.p_monotone,
                        None,
                        params.rules,
                        &mut rng,
                    )
                    .simplify()
                })
                .collect();
            assert_eq!(bred, mutated);
        }
    }

    #[test]
    fn holds_reads_the_status_objective() {
        assert!(scored("a", 1.0, 0.0).holds());
        assert!(!scored("a", 0.0, 1.0).holds());
    }

    #[test]
    fn the_gate_strengthens_holders_and_weakens_the_rest() {
        // At share 1 and no crossover, each child is its parent's monotone
        // rewrite after the same draws, in the direction the gate gives.
        let atoms: Vec<Arc<str>> = ["a", "b"].into_iter().map(Arc::from).collect();
        let archive = vec![scored("G (a -> X b)", 0.0, 1.0), scored("F b", 1.0, 0.2)];
        let parents: Vec<&Scored> = vec![&archive[0], &archive[1]];
        let params = Params {
            crossover_rate: 0.0,
            p_monotone: 1.0,
            steering: Steering::Gated,
            ..Params::new(1, 2)
        };
        for seed in 0..50 {
            let bred = breed(&parents, &archive, &atoms, &params, &mut Rng::new(seed));
            let mut rng = Rng::new(seed);
            let expected: Vec<Formula> = parents
                .iter()
                .map(|p| {
                    assert!(!rng.chance(0.0));
                    assert!(rng.chance(MUTATION_RATE));
                    let direction = if p.holds() {
                        Direction::Strengthen
                    } else {
                        Direction::Weaken
                    };
                    mutate(
                        &p.formula,
                        &atoms,
                        1.0,
                        Some(direction),
                        params.rules,
                        &mut rng,
                    )
                    .simplify()
                })
                .collect();
            assert_eq!(bred, expected);
        }
    }

    /// The parents, rates and steering of the two breeding-order tests: both
    /// steps fire often, and a gated rewrite shows which status it read.
    fn order_params(mutate_first: bool) -> Params {
        Params {
            crossover_rate: 0.5,
            p_monotone: 1.0,
            steering: Steering::Gated,
            mutate_first,
            ..Params::new(1, 3)
        }
    }

    #[test]
    fn mutation_draws_the_vocabulary_besides_phi() {
        let phi = f("G (a -> F b)");
        let vocabulary: Vec<Arc<str>> = ["b", "c"].into_iter().map(Arc::from).collect();
        let params = Params {
            vocabulary: vocabulary.leak(),
            ..Params::new(1, 1)
        };
        assert_eq!(
            Params::new(1, 1).atoms(&phi),
            [Arc::from("a"), Arc::from("b")]
        );
        assert_eq!(params.atoms(&phi), ["a", "b", "c"].map(Arc::from));
    }

    #[test]
    fn the_default_order_keeps_its_random_stream() {
        // The draws of the order before `mutate_first` existed, written out:
        // chance, partner from every slot, graft, then the mutation.
        assert!(!Params::new(1, 1).mutate_first);
        let atoms: Vec<Arc<str>> = ["a", "b"].into_iter().map(Arc::from).collect();
        let pool = vec![scored("G (a -> X b)", 0.0, 1.0), scored("F b", 1.0, 0.2)];
        let parents: Vec<&Scored> = vec![&pool[0], &pool[1], &pool[0]];
        let params = order_params(false);
        for seed in 0..200 {
            let mut bred_rng = Rng::new(seed);
            let bred = breed(&parents, &pool, &atoms, &params, &mut bred_rng);
            let mut rng = Rng::new(seed);
            for (parent, bred) in parents.iter().zip(bred) {
                let mut child = parent.formula.clone();
                let mut forced = Some(if parent.holds() {
                    Direction::Strengthen
                } else {
                    Direction::Weaken
                });
                if rng.chance(0.5) {
                    let partner = rng.below(pool.len());
                    child = crossover(&child, &pool[partner].formula, &mut rng);
                    forced = None;
                }
                child = mutate(&child, &atoms, 1.0, forced, params.rules, &mut rng);
                assert_eq!(bred, child.simplify());
            }
            assert_eq!(bred_rng.below(1 << 40), rng.below(1 << 40));
        }
    }

    #[test]
    fn mutate_first_gates_every_mutation_and_then_crosses_a_distinct_partner() {
        // Slot 0 and slot 2 hold one formula, so either one's only partner
        // is slot 1.
        let atoms: Vec<Arc<str>> = ["a", "b"].into_iter().map(Arc::from).collect();
        let pool = vec![
            scored("G (a -> X b)", 0.0, 1.0),
            scored("F b", 1.0, 0.2),
            scored("G (a -> X !!b)", 0.0, 1.0),
        ];
        let parents: Vec<&Scored> = pool.iter().collect();
        let params = order_params(true);
        let mut crossed = 0;
        for seed in 0..200 {
            let bred = breed(&parents, &pool, &atoms, &params, &mut Rng::new(seed));
            let mut rng = Rng::new(seed);
            for (slot, bred) in bred.into_iter().enumerate() {
                let (forced, partners): (_, &[usize]) = match slot {
                    1 => (Direction::Strengthen, &[0, 2]),
                    _ => (Direction::Weaken, &[1]),
                };
                let parent = &pool[slot].formula;
                let mut child = mutate(parent, &atoms, 1.0, Some(forced), params.rules, &mut rng);
                if rng.chance(0.5) {
                    let partner = partners[rng.below(partners.len())];
                    child = crossover(&child, &pool[partner].formula, &mut rng);
                    crossed += 1;
                }
                assert_eq!(bred, child.simplify());
            }
        }
        assert!(crossed > 200, "{crossed}");
    }

    #[test]
    fn mutate_first_never_crosses_without_a_distinct_partner() {
        // One member, or copies of one formula: the child is the mutant at
        // any crossover rate.
        let atoms: Vec<Arc<str>> = ["a", "b"].into_iter().map(Arc::from).collect();
        let lone = scored("G (a -> X b)", 0.0, 1.0);
        let params = Params {
            crossover_rate: 1.0,
            ..order_params(true)
        };
        for pool in [vec![lone.clone()], vec![lone.clone(); 3]] {
            for seed in 0..50 {
                let bred = breed(&[&pool[0]], &pool, &atoms, &params, &mut Rng::new(seed));
                let mut rng = Rng::new(seed);
                let weaken = Some(Direction::Weaken);
                let mutant = mutate(&lone.formula, &atoms, 1.0, weaken, params.rules, &mut rng);
                assert_eq!(bred, [mutant.simplify()]);
            }
        }
    }

    #[test]
    fn the_archive_keeps_each_distinct_holder_once() {
        let mut archive = Archive::default();
        archive.record(&[scored("F b", 1.0, 0.2), scored("G a", 0.0, 0.5)]);
        archive.record(&[scored("F !!b", 1.0, 0.2), scored("G b", 1.0, 0.4)]);
        let names: Vec<String> = (archive.members.iter())
            .map(|s| s.formula.to_string())
            .collect();
        assert_eq!(names, [f("F b").to_string(), f("G b").to_string()]);
    }

    #[test]
    fn the_archive_pool_is_the_population_and_the_archive_cut_to_size() {
        // The population lost `G b`, which dominates its holder `F b`; the
        // pool gets it back, and the cut is `select` over both.
        let population = vec![
            scored("phi", 0.0, 1.0),
            scored("F b", 1.0, 0.2),
            scored("F b", 1.0, 0.2),
        ];
        let archive = vec![scored("F b", 1.0, 0.2), scored("G b", 1.0, 0.6)];
        for size in [1, 2, 3, 5] {
            let pooled = pool_archive(population.clone(), &archive, size, Status::Binary, false);
            let mut pool = population.clone();
            pool.extend(archive.clone());
            let names =
                |p: &[Scored]| -> Vec<String> { p.iter().map(|s| s.formula.to_string()).collect() };
            assert_eq!(names(&pooled), names(&select(pool, size, Status::Binary)));
            assert_eq!(pooled.len(), size);
            // The first front is `phi` and `G b`.
            if size >= 2 {
                assert!(names(&pooled).contains(&"G b".to_string()), "{size}");
            }
        }
    }

    #[test]
    fn the_archive_and_the_axes_keep_the_budget() {
        let found = std::process::Command::new("ltlf2dfa")
            .arg("--version")
            .output()
            .is_ok();
        if !found {
            eprintln!("skipping the archive search test: ltlf2dfa not on PATH");
            return;
        }
        let limits = Limits {
            timeout: std::time::Duration::from_secs(60),
            memory_bytes: 1 << 31,
        };
        let traces = "semantics finite\natoms a b c\n\
                      + 110 011 111 010 111\n\
                      + 011 111 110 011\n\
                      + 111 010 110\n";
        let phi = f("G a & G b");
        let run_with = |params: Params, objectives: Objectives| {
            let set = crate::oracle::traces::TraceSet::parse(traces).unwrap();
            let mut oracle = Oracle::memo_only(set);
            let mut counter =
                Counter::new(&phi, Semantics::Finite, limits).with_objectives(objectives);
            search(
                &phi,
                &mut oracle,
                &mut counter,
                &Formula::tt(),
                params,
                limits,
                &mut Rng::new(7),
            )
        };
        let base = Params {
            status: Status::Binary,
            ..Params::new(4, 6)
        };
        let run = |archive: bool, objectives: Objectives| {
            run_with(Params { archive, ..base }, objectives)
        };
        let (plain, _, plain_budget) = run(false, Objectives::Semantic);
        let (pooled, _, budget) = run(true, Objectives::Semantic);
        // The archive breeds nothing, so the run is the same one but for
        // its clock readings.
        let holders = |b: &Budget| -> Vec<usize> { b.progress.iter().map(|p| p.holders).collect() };
        assert_eq!(holders(&budget), holders(&plain_budget));
        assert_eq!(budget.progress.len(), 1 + 4);
        assert_eq!(budget.progress[4].holders, budget.archive);
        assert!(budget.progress.is_sorted_by_key(|p| p.time));
        let untimed = |b: &Budget| Budget {
            progress: Vec::new(),
            ..b.clone()
        };
        assert_eq!(untimed(&budget), untimed(&plain_budget));
        assert_eq!(budget.bred, 1 + 4 * 6);
        assert!(budget.archive >= 1, "{budget:?}");
        assert_eq!(pooled.len(), 6);
        let before: HashSet<Formula> = plain.iter().map(|s| s.formula.canonical()).collect();
        assert!(
            (pooled.iter()).all(|s| s.holds() || before.contains(&s.formula.canonical())),
            "{pooled:?}"
        );
        let (axes, _, axes_budget) = run(false, Objectives::Axes);
        assert_eq!(axes_budget.bred, budget.bred);
        for s in &axes {
            assert_eq!(s.objectives.len(), 4, "{s:?}");
            assert!(s.objectives[SEMANTIC..]
                .iter()
                .all(|x| (0.0..=1.0).contains(x)));
        }
        if let Some(phi) = axes.iter().find(|s| s.formula == phi) {
            assert_eq!(phi.objectives[CLOSENESS], 1.0);
        }
        // Parents from the archive and semantic deduplication change which
        // candidates breed, not how many.
        for objectives in [Objectives::Semantic, Objectives::Axes] {
            let tweaked = Params {
                archive_parents: 0.5,
                semantic_dedup: true,
                ..base
            };
            let (population, _, budget) = run_with(tweaked, objectives);
            assert_eq!(budget.bred, 1 + 4 * 6);
            assert_eq!(population.len(), 6);
        }
    }

    #[test]
    fn semantic_dedup_ranks_one_member_per_class_first() {
        let member = |text: &str, status: f64, similarity: f64, semantic: f64| Scored {
            formula: f(text),
            objectives: vec![status, similarity, semantic],
        };
        // `F b` and `F (b | a & b)` share a class, so the less similar one
        // goes below `G b`, which plain selection would cut.
        let pool = || {
            vec![
                member("F (b | a & b)", 1.0, 0.3, 0.5),
                member("F b", 1.0, 0.4, 0.5),
                member("G b", 1.0, 0.2, 0.4),
            ]
        };
        let names = |p: Vec<Scored>| -> Vec<String> {
            let mut v: Vec<String> = p.iter().map(|s| s.formula.to_string()).collect();
            v.sort();
            v
        };
        assert_eq!(
            names(select_with(pool(), 2, Status::Binary, None, true)),
            names(vec![
                member("F b", 1.0, 0.0, 0.0),
                member("G b", 1.0, 0.0, 0.0)
            ])
        );
        assert_eq!(
            names(select_with(pool(), 2, Status::Binary, None, false)),
            names(vec![
                member("F (b | a & b)", 1.0, 0.0, 0.0),
                member("F b", 1.0, 0.0, 0.0)
            ])
        );
        // Short of distinct members, the class's other member fills a slot.
        let filled = select_with(pool(), 4, Status::Binary, None, true);
        assert_eq!(filled.len(), 4);
        assert!(filled.iter().any(|s| s.formula == f("F (b | a & b)")));
    }
}
