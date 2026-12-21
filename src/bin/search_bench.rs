//! Runs one repair search on any back end and prints one JSON line, for
//! the binary-against-graded ablation in `docs/dev/search.md` ("Measured
//! runs"). The `weaken` binary is the user's entry point; this one adds the
//! other back ends and the status flag.
//!
//! ```text
//! search_bench --backend nuxmv|explicit|spin|tapaal|traces --model PATH
//!     [--atoms a,b,...] [--ltl 'φ'] [--property ID]
//!     --seed N --generations G --population P
//!     --status binary|graded|graded-feasible|graded-reserve-D
//!     [--timeout SECS] [--memory-mb MB]
//!     [--initial ignore|flag|filter] [--search ga|random]
//!     [--semantic accepted|rejected|strength] [--objectives semantic|axes]
//!     [--crossover-rate R] [--monotone-share R]
//!     [--monotone-direction both|weaken|gated] [--rules peredur|ordered]
//!     [--demotion off|on] [--climb off|on] [--archive off|on]
//!     [--archive-parents R] [--semantic-dedup off|on]
//!     [--mutate-first off|on]
//!     [--abstraction on|off] [--log-queries PATH] [--deadline SECS]
//!     [--vocabulary a,b,...]
//! ```
//!
//! - `nuxmv`: `--model` is an SMV file, `--atoms` its DEFINEs and `--ltl`
//!   φ; the exclusive groups come from the DEFINEs, as in `weaken`.
//! - `explicit`: `--model` is a RERS parallel Promela file, explored into a
//!   Kripke structure; the atoms are its actions, which form one exclusive
//!   group, since one action holds per state.
//! - `spin`: `--model` is a stepwise Promela file from
//!   `bench/beem/search_models.py`, `--atoms` its atom macros.
//! - `tapaal`: `--model` is an MCC instance directory and `--property` the
//!   full id of one LTL property, which gives the atoms, and φ unless
//!   `--ltl` does.
//! - `traces`: `--model` is a trace-set file (`oracle::traces`) and `--ltl`
//!   φ. M is its positive traces, read under its semantics, behind
//!   `Oracle::memo_only` as in `weaken --traces`.
//!
//! Mutation draws φ's atoms, and those of `--vocabulary` besides. Every
//! group keeps only these.
//! `--timeout` and `--memory-mb` bound each back-end call (default 120 s
//! and 4096 MB). Every instance but a satisfied one (M ⊨ φ) is searched,
//! a degenerate one (M ⊨ ¬φ) included, since a repair need not weaken φ.
//! `--initial flag` finds the initial-state
//! predicate Init of M over φ's atoms ([`initial`]) and marks each repair
//! that I ∧ Init implies; `--initial filter` also puts I ∧ Init in place of
//! I in the search's validity filter and the gate, so those repairs drop
//! ("Triviality at the initial state" in `docs/dev/search.md`). `filter`
//! is the default; `ignore` asks nothing. `--search random` runs the
//! random-mutation baseline ([`random_search`]) in place of the genetic
//! search, the default `ga`. `--semantic rejected` counts the
//! model-counting similarity over the negations ([`Side::Rejected`]), and
//! `--semantic strength` scores strength alone, the log share of all lassos
//! that a candidate rejects ([`Side::Strength`]), each in place of the
//! default `accepted`. `--objectives axes` replaces that objective with
//! two, strength and closeness ([`Objectives::Axes`]); it takes no
//! `--semantic`, and each repair's `semantic` field then holds its strength.
//! `--crossover-rate` and
//! `--monotone-share`, each in [0, 1], set [`Params::crossover_rate`] and
//! [`Params::p_monotone`] for the rate sweep (defaults 0.1 and 0.25).
//! `--monotone-direction weaken` makes every monotone rewrite weaken
//! ([`Steering::Weaken`]) and `gated` picks the direction from the parent's
//! status ([`Steering::Gated`]), in place of the default `both`. `--rules ordered`
//! adds the order-guided monotone rules ([`RuleSet::Ordered`]) to the
//! default `peredur` set. `--demotion on` moves a strictly implied holder
//! one front down at selection ([`Params::demotion`]), and `--climb on`
//! climbs each repair through proved strengthenings before the gate's last
//! maximality step ([`gate_climbed`]); both are off by default.
//! `--archive on` pools the genetic search's final population with every
//! distinct holder it saw before the last cut ([`Params::archive`]).
//! `--archive-parents R`, in [0, 1], breeds each slot from a holder drawn
//! from that archive at rate R ([`Params::archive_parents`], default 0),
//! and `--semantic-dedup on` keeps one member per semantic class at
//! selection ([`Params::semantic_dedup`]); both are for `--search ga`.
//! `--mutate-first on` breeds each slot by mutation and then crossover with
//! a distinct partner ([`Params::mutate_first`]), under either search.
//! `explicit` puts a localisation abstraction in front of the structure
//! ([`Abstraction`]), which keeps every verdict and adds its counts to the
//! JSON line; `--abstraction off` leaves it out, and the flag is for
//! `explicit` only. `--log-queries PATH` writes each formula
//! that reaches the back end to PATH, one per line, for
//! `examples/abstraction_replay.rs`. The JSON line holds the instance class, the repairs with
//! their simplified forms, similarities, whether Spot proves each a
//! weakening, and its `kept` and `share` ([`Counter::drifts`]; `null`
//! where a count failed), the pairs the gate's maximality step asked, the
//! search that ran, its objectives and archive flag, the candidates it bred
//! and scored, the distinct holders it saw (`archive_size`), their number
//! and the time on the clock of `wall` at the end of each generation
//! (`generation_holders`, `generation_times`, φ's score being generation 0),
//! the first generation with one and its time (`null` with none), under
//! `--climb on` what the gate gives without the climb (`pre_climb`: its
//! repairs, errors, pairs, and wall time, `null` otherwise), and the counters of the oracle, the counter and the
//! grader. It is read by `bench/graded_stats.py`. `stopped_by` is
//! `generations` (`null` with no search), or `killed` on the line that the
//! run writes on SIGTERM before it exits with status 143: that line has the
//! counters so far, and `null` for what the rest of the run would have
//! given, `repairs` included ("Killed runs" in `docs/dev/search.md`).
//!
//! `--deadline SECS` is the wall time from the start by which the run has
//! written its output ([`Deadline`]). The search stops before it, which
//! makes `stopped_by` `deadline`, and near it the gate and the climb leave
//! their open questions undecided. The JSON line then has a `deadline`
//! object that says what was left out ("Run deadline" in
//! `docs/dev/search.md`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::{Arc, LazyLock, Mutex};
use std::time::{Duration, Instant};

use gawain::count::{Counter, Counts, Objectives, Side};
use gawain::instance::{classify, initial, Instance};
use gawain::ltl::{BinaryOp, Formula};
use gawain::mcc::{properties, Net};
use gawain::oracle::abstraction::Abstraction;
use gawain::oracle::explicit::Explicit;
use gawain::oracle::nuxmv::{exclusive_groups, Nuxmv};
use gawain::oracle::process::{cut_calls, on_sigterm, set_cutoff, Limits};
use gawain::oracle::spin::Spin;
use gawain::oracle::tapaal::Tapaal;
use gawain::oracle::traces::TraceSet;
use gawain::oracle::{
    implications_each, Backend, Counters, Lasso, Oracle, Semantics, Verdict, Words,
};
use gawain::rers::Model;
use gawain::search::{
    gate, gate_climbed, invariant, random_search, search, Budget, ClimbCounts, GateCut,
    GradeCounts, Params, Repair, Rng, RuleSet, Spent, Status, Steering,
};

const USAGE: &str = "usage: search_bench --backend nuxmv|explicit|spin|tapaal|traces --model PATH [--atoms a,b,...] [--ltl 'φ'] [--property ID] --seed N --generations G --population P --status binary|graded|graded-feasible|graded-reserve-D [--timeout SECS] [--memory-mb MB] [--initial ignore|flag|filter] [--search ga|random] [--semantic accepted|rejected|strength] [--objectives semantic|axes] [--crossover-rate R] [--monotone-share R] [--monotone-direction both|weaken|gated] [--rules peredur|ordered] [--demotion off|on] [--climb off|on] [--archive off|on] [--archive-parents R] [--semantic-dedup off|on] [--mutate-first off|on] [--abstraction on|off] [--log-queries PATH] [--deadline SECS] [--vocabulary a,b,...]";

/// Each `ltlfilt` and `ltl2tgba` batch, as in `weaken`.
const SPOT_LIMITS: Limits = Limits {
    timeout: Duration::from_secs(120),
    memory_bytes: 4 << 30,
};
/// Each Spot exec of the search and of the gate's pruning, as in `weaken`.
const SEARCH_LIMITS: Limits = Limits {
    timeout: Duration::from_secs(2),
    memory_bytes: 4 << 30,
};
/// Each exec of the gate's proof of φ ⇒ φ', as in `weaken`.
const GATE_LIMITS: Limits = Limits {
    timeout: Duration::from_secs(10),
    memory_bytes: 4 << 30,
};

/// What the run has gathered so far, for the line written on SIGTERM.
#[derive(Default)]
struct Live {
    /// The JSON object so far, with no closing brace.
    head: Mutex<String>,
    spent: Mutex<Spent>,
    counters: Mutex<Counters>,
    /// Locked for good by whichever thread prints the one line.
    printing: Mutex<()>,
}

static LIVE: LazyLock<Live> = LazyLock::new(Live::default);

impl Live {
    /// Keeps `head` as the fields known so far.
    fn set_head(&self, head: &str) {
        *self.head.lock().expect("the head") = head.to_string();
    }

    /// Prints `out`, an object with a trailing comma and no closing brace,
    /// unless the other thread has begun to print, when this never returns.
    fn print(&self, mut out: String) {
        std::mem::forget(self.printing.lock().expect("the output"));
        out.pop();
        println!("{out}}}");
    }

    /// Prints the line of a run stopped at its cap: the fields written so
    /// far, the counters as of the last step that published them, and
    /// `null` for what only the rest of the run would have given.
    fn print_killed(&self, start: Instant) {
        let mut out = self.head.lock().expect("the head").clone();
        let spent = self.spent.lock().expect("the search's record").clone();
        let counters = *self.counters.lock().expect("the counters");
        // Quotes in a string value are escaped, so this matches names only.
        let has = |out: &str, name: &str| out.contains(&format!("\"{name}\":"));
        if out.is_empty() {
            out.push('{');
        }
        if !has(&out, "bred") {
            budget_fields(&mut out, &spent.budget, start);
            count_fields(&mut out, &spent.counts, false);
        }
        for name in [
            "phi",
            "seed",
            "instance",
            "best_failing_status",
            "holding",
            "climb_steps",
            "climb_checked",
            "climb_pairs",
            "climb_refuted",
            "climb_site_pairs",
            "climb_site_skipped",
            "gate_errors",
            "pruning_pairs",
            "pruning_refuted",
            "phi_unsatisfiable",
            "pre_climb",
            "repairs",
            "search_wall",
            "gate_wall",
        ] {
            if !has(&out, name) {
                field(&mut out, name, "null");
            }
        }
        field(&mut out, "stopped_by", "\"killed\"");
        oracle_fields(&mut out, &counters, &spent.grading);
        field(&mut out, "wall", &seconds(start.elapsed()));
        self.print(out);
    }
}

/// The times of a run under `--deadline`, as PEREDUR's `"finish"` mode
/// sets them. The search stops a reserve before the deadline: a twentieth
/// of it, between 30 and 600 s, and at most half of it. The last tool call
/// ends a margin before it, for the work in process that nothing interrupts:
/// a tenth of the reserve, between 5 and 60 s, and at most half of it.
struct Deadline {
    limit: Duration,
    stop: Duration,
    end: Duration,
}

impl Deadline {
    fn new(limit: Duration) -> Self {
        let within =
            |x: Duration, low, high| x.clamp(Duration::from_secs(low), Duration::from_secs(high));
        let reserve = within(limit / 20, 30, 600).min(limit / 2);
        let margin = within(reserve / 10, 5, 60).min(reserve / 2);
        Deadline {
            limit,
            stop: limit - reserve,
            end: limit - margin,
        }
    }

    /// The `deadline` object of the JSON line.
    fn json(&self, budget: &Budget, cut: &GateCut) -> String {
        let discarded = match budget.discarded {
            true => budget.progress.len().to_string(),
            false => "null".to_string(),
        };
        let mut out = String::from("{");
        field(&mut out, "limit", &seconds(self.limit));
        field(&mut out, "stop", &seconds(self.stop));
        field(&mut out, "end", &seconds(self.end));
        field(&mut out, "stopped_search", &budget.stopped.to_string());
        field(&mut out, "discarded_generation", &discarded);
        field(&mut out, "cut_calls", &cut_calls().to_string());
        field(&mut out, "filter_cut", &cut.filter.to_string());
        field(
            &mut out,
            "unchecked_pairs",
            &cut.unchecked_pairs.to_string(),
        );
        field(&mut out, "flags_cut", &cut.flags.to_string());
        field(&mut out, "climb_stopped", &cut.climb_stopped.to_string());
        field(
            &mut out,
            "climb_discarded",
            &cut.climb_discarded.to_string(),
        );
        out.pop();
        out + "}"
    }
}

#[derive(Default)]
struct Args {
    backend: String,
    model: String,
    atoms: Vec<String>,
    ltl: Option<Formula>,
    property: Option<String>,
    seed: u64,
    generations: usize,
    population: usize,
    status: Option<Status>,
    timeout: u64,
    memory_mb: u64,
    initial: Initial,
    random: bool,
    side: Side,
    objectives: Objectives,
    crossover_rate: f64,
    p_monotone: f64,
    steering: Steering,
    rules: RuleSet,
    demotion: bool,
    climb: bool,
    archive: bool,
    archive_parents: f64,
    semantic_dedup: bool,
    mutate_first: bool,
    abstraction: Option<bool>,
    log_queries: Option<String>,
    vocabulary: Vec<String>,
    deadline: Option<Deadline>,
}

/// What `--initial` asks of the initial-state predicate.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Initial {
    /// Nothing.
    Ignore,
    /// Find it and mark the repairs it makes trivial.
    Flag,
    /// Also conjoin it to the invariant, so those repairs drop.
    #[default]
    Filter,
}

/// The parts of a comma-separated list.
fn list(value: &str) -> Vec<String> {
    let parts = value.split(',').map(str::trim);
    parts
        .filter(|a| !a.is_empty())
        .map(str::to_string)
        .collect()
}

fn parse_args() -> Result<Args, String> {
    let mut args = Args {
        timeout: 120,
        memory_mb: 4096,
        crossover_rate: Params::new(0, 0).crossover_rate,
        p_monotone: Params::new(0, 0).p_monotone,
        ..Args::default()
    };
    let mut given = std::env::args().skip(1);
    while let Some(flag) = given.next() {
        let value = given.next().ok_or(format!("{flag} needs a value"))?;
        let rate = || match value.parse::<f64>() {
            Ok(r) if (0.0..=1.0).contains(&r) => Ok(r),
            _ => Err(format!("{flag} {value}: a number in [0, 1]")),
        };
        let number = || {
            value
                .parse::<u64>()
                .map_err(|e| format!("{flag} {value}: {e}"))
        };
        match flag.as_str() {
            "--backend" => args.backend = value.clone(),
            "--model" => args.model = value.clone(),
            "--atoms" => args.atoms = list(&value),
            "--vocabulary" => args.vocabulary = list(&value),
            "--ltl" => args.ltl = Some(value.parse().map_err(|e| format!("--ltl: {e}"))?),
            "--property" => args.property = Some(value.clone()),
            "--seed" => args.seed = number()?,
            "--generations" => args.generations = number()? as usize,
            "--population" => args.population = number()? as usize,
            "--status" => {
                args.status = Some(match value.as_str() {
                    "graded" => Status::Graded,
                    "binary" => Status::Binary,
                    "graded-feasible" => Status::GradedFeasible,
                    other => match other.strip_prefix("graded-reserve-").map(str::parse) {
                        Some(Ok(divisor)) if divisor >= 1 => Status::GradedReserve(divisor),
                        _ => {
                            return Err(format!(
                            "--status {value}: binary, graded, graded-feasible or graded-reserve-D"
                        ))
                        }
                    },
                })
            }
            "--timeout" => args.timeout = number()?,
            "--memory-mb" => args.memory_mb = number()?,
            "--initial" => {
                args.initial = match value.as_str() {
                    "ignore" => Initial::Ignore,
                    "flag" => Initial::Flag,
                    "filter" => Initial::Filter,
                    _ => return Err(format!("--initial {value}: ignore, flag or filter")),
                }
            }
            "--search" => {
                args.random = match value.as_str() {
                    "random" => true,
                    "ga" => false,
                    _ => return Err(format!("--search {value}: ga or random")),
                }
            }
            "--crossover-rate" => args.crossover_rate = rate()?,
            "--monotone-share" => args.p_monotone = rate()?,
            "--monotone-direction" => {
                args.steering = match value.as_str() {
                    "both" => Steering::Coin,
                    "weaken" => Steering::Weaken,
                    "gated" => Steering::Gated,
                    _ => {
                        return Err(format!(
                            "--monotone-direction {value}: both, weaken or gated"
                        ))
                    }
                }
            }
            "--abstraction" => {
                args.abstraction = match value.as_str() {
                    "on" => Some(true),
                    "off" => Some(false),
                    _ => return Err(format!("--abstraction {value}: on or off")),
                }
            }
            "--deadline" => {
                args.deadline = match number()? {
                    0 => return Err("--deadline needs at least 1 s".into()),
                    n => Some(Deadline::new(Duration::from_secs(n))),
                }
            }
            "--log-queries" => args.log_queries = Some(value.clone()),
            "--archive-parents" => args.archive_parents = rate()?,
            "--demotion" | "--climb" | "--archive" | "--semantic-dedup" | "--mutate-first" => {
                let on = match value.as_str() {
                    "on" => true,
                    "off" => false,
                    _ => return Err(format!("{flag} {value}: off or on")),
                };
                match flag.as_str() {
                    "--demotion" => args.demotion = on,
                    "--climb" => args.climb = on,
                    "--archive" => args.archive = on,
                    "--semantic-dedup" => args.semantic_dedup = on,
                    _ => args.mutate_first = on,
                }
            }
            "--rules" => {
                args.rules = match value.as_str() {
                    "peredur" => RuleSet::Peredur,
                    "ordered" => RuleSet::Ordered,
                    _ => return Err(format!("--rules {value}: peredur or ordered")),
                }
            }
            "--semantic" => {
                args.side = match value.as_str() {
                    "accepted" => Side::Accepted,
                    "rejected" => Side::Rejected,
                    "strength" => Side::Strength,
                    _ => {
                        return Err(format!(
                            "--semantic {value}: accepted, rejected or strength"
                        ))
                    }
                }
            }
            "--objectives" => {
                args.objectives = match value.as_str() {
                    "semantic" => Objectives::Semantic,
                    "axes" => Objectives::Axes,
                    _ => return Err(format!("--objectives {value}: semantic or axes")),
                }
            }
            _ => return Err(format!("unknown flag {flag}")),
        }
    }
    if args.model.is_empty() || args.population == 0 || args.status.is_none() {
        return Err("--model, --population and --status are required".into());
    }
    if args.objectives == Objectives::Axes && args.side != Side::Accepted {
        return Err("--objectives axes takes no --semantic".into());
    }
    if args.archive && args.random {
        return Err("--archive on needs --search ga".into());
    }
    if (args.archive_parents > 0.0 || args.semantic_dedup) && args.random {
        return Err("--archive-parents and --semantic-dedup need --search ga".into());
    }
    if args.abstraction.is_some() && args.backend != "explicit" {
        return Err(format!(
            "--abstraction needs --backend explicit, not {}",
            args.backend
        ));
    }
    Ok(args)
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("search_bench: {e}\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<(), String> {
    let args = parse_args()?;
    let start = Instant::now();
    on_sigterm(move || LIVE.print_killed(start));
    set_cutoff(args.deadline.as_ref().map(|d| start + d.end));
    let limits = Limits {
        timeout: Duration::from_secs(args.timeout),
        memory_bytes: args.memory_mb << 20,
    };
    let read = |path: &str| std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"));
    let need_phi = || args.ltl.clone().ok_or("--ltl is required");
    match args.backend.as_str() {
        "nuxmv" => {
            let phi = need_phi()?;
            let groups = exclusive_groups(&read(&args.model)?);
            let backend = Nuxmv::new(&args.model, &args.atoms, limits);
            search_on(&args, backend, phi, &args.atoms, groups, start, |_, _| {})
        }
        "explicit" => {
            let phi = need_phi()?;
            let model = Model::parse(&read(&args.model)?).map_err(|e| e.to_string())?;
            let kripke = model.explore().map_err(|e| e.to_string())?;
            let atoms: Vec<String> = kripke.atoms().iter().map(|a| a.to_string()).collect();
            let groups = vec![kripke.atoms().to_vec()];
            if args.abstraction == Some(false) {
                let backend = Explicit::new(kripke, limits);
                return search_on(&args, backend, phi, &atoms, groups, start, |_, _| {});
            }
            let backend = Abstraction::new(model, kripke, limits);
            search_on(
                &args,
                backend,
                phi,
                &atoms,
                groups,
                start,
                report_abstraction,
            )
        }
        "spin" => {
            let phi = need_phi()?;
            let backend = Spin::stepwise(&args.model, &args.atoms, limits)?;
            search_on(
                &args,
                backend,
                phi,
                &args.atoms,
                Vec::new(),
                start,
                |_, _| {},
            )
        }
        "tapaal" => {
            let dir = PathBuf::from(&args.model);
            let id = args.property.clone().ok_or("--property is required")?;
            let exam = id.rsplit('-').nth(1).ok_or("not an MCC property id")?;
            let pnml = dir.join("model.pnml");
            let net = Net::parse(&read(&pnml.to_string_lossy())?)?;
            let xml = read(&dir.join(format!("{exam}.xml")).to_string_lossy())?;
            let property = properties(&xml, &net)?
                .into_iter()
                .find(|p| p.id == id)
                .ok_or(format!("{id}: not in {exam}.xml"))?;
            let atoms: Vec<String> = property.atoms.iter().map(|(a, _)| a.to_string()).collect();
            let backend = Tapaal::new(&pnml, net, property.atoms, limits);
            search_on(
                &args,
                backend,
                args.ltl.clone().unwrap_or(property.formula),
                &atoms,
                Vec::new(),
                start,
                |_, _| {},
            )
        }
        "traces" => {
            let phi = need_phi()?;
            let set =
                TraceSet::parse(&read(&args.model)?).map_err(|e| format!("{}: {e}", args.model))?;
            let atoms: Vec<String> = set.atoms().iter().map(|a| a.to_string()).collect();
            search_on(&args, set, phi, &atoms, Vec::new(), start, |_, _| {})
        }
        other => Err(format!("unknown back end {other}")),
    }
}

/// Classifies, searches, gates and prints the JSON line, with the back
/// end's own fields from `report`.
fn search_on<B: Backend>(
    args: &Args,
    backend: B,
    phi: Formula,
    atoms: &[String],
    groups: Vec<Vec<Arc<str>>>,
    start: Instant,
    report: impl FnOnce(&B, &mut String),
) -> Result<(), String> {
    let mut used = phi.atoms();
    used.extend(args.vocabulary.iter().map(|a| Arc::from(&**a)));
    if let Some(missing) = used.iter().find(|a| !atoms.iter().any(|b| b == &***a)) {
        return Err(format!("the atoms lack {missing}"));
    }
    let groups: Vec<Vec<Arc<str>>> = groups
        .into_iter()
        .map(|g| {
            g.into_iter()
                .filter(|a| used.contains(a))
                .collect::<Vec<_>>()
        })
        .filter(|g| g.len() > 1)
        .collect();
    let invariant = invariant(&groups);
    let words = Words::sample(atoms.iter().map(String::as_str), args.seed);
    let log = match &args.log_queries {
        Some(path) => Some(std::fs::File::create(path).map_err(|e| format!("{path}: {e}"))?),
        None => None,
    };
    let backend = Logged {
        inner: backend,
        log: log.map(std::io::BufWriter::new),
    };
    // A back end that lists its runs is a trace set, which answers faster
    // than tiers 1 and 2, as in `weaken --traces`.
    let mut oracle = match backend.runs() {
        Some(_) => Oracle::memo_only(backend),
        None => Oracle::new(backend, words, SPOT_LIMITS),
    };
    oracle.publish_counters(&LIVE.counters);
    let mut out = String::from("{");
    field(&mut out, "phi", &json(&phi.to_string()));
    field(&mut out, "seed", &args.seed.to_string());
    let status = match args.status {
        Some(Status::Graded) => "graded".to_string(),
        Some(Status::GradedFeasible) => "graded-feasible".to_string(),
        Some(Status::GradedReserve(divisor)) => format!("graded-reserve-{divisor}"),
        _ => "binary".to_string(),
    };
    field(&mut out, "status", &json(&status));
    let which = if args.random { "random" } else { "ga" };
    field(&mut out, "search", &json(which));
    let objectives = match args.objectives {
        Objectives::Semantic => "semantic",
        Objectives::Axes => "axes",
    };
    field(&mut out, "objectives", &json(objectives));
    field(&mut out, "archive", &args.archive.to_string());
    field(
        &mut out,
        "archive_parents",
        &args.archive_parents.to_string(),
    );
    field(&mut out, "semantic_dedup", &args.semantic_dedup.to_string());
    field(&mut out, "mutate_first", &args.mutate_first.to_string());
    LIVE.set_head(&out);
    let class = match classify(&phi, &mut oracle) {
        Instance::Satisfied => "satisfied".to_string(),
        Instance::Degenerate => "degenerate".to_string(),
        Instance::Proper { unknown } => format!("proper{}", "?".repeat(unknown.len())),
    };
    field(&mut out, "instance", &json(&class));
    // I ∧ Init, when Init was asked for and found.
    let mut trivial_at_start = None;
    let mut invariant = invariant;
    if args.initial != Initial::Ignore {
        let asked = Instant::now();
        let calls = oracle.counters().backend_calls;
        let found = initial(&used, &mut oracle);
        let calls = oracle.counters().backend_calls - calls;
        field(&mut out, "initial_calls", &calls.to_string());
        let time = asked.elapsed().as_secs_f64();
        field(&mut out, "initial_time", &format!("{time:.3}"));
        match found {
            Ok(init) => {
                field(&mut out, "initial", &json(&init.simplify().to_string()));
                let both = Formula::binary(BinaryOp::And, invariant.clone(), init).simplify();
                if args.initial == Initial::Filter {
                    invariant = both.clone();
                }
                trivial_at_start = Some(both);
            }
            Err(reason) => field(&mut out, "initial_error", &json(&reason)),
        }
    }
    LIVE.set_head(&out);
    let mut repairs = String::from("[]");
    let mut grading = Default::default();
    let mut search_wall = 0.0;
    let mut gate_wall = 0.0;
    let mut stopped = "null";
    let mut spent = Budget::default();
    let mut cut = GateCut::default();
    if class != "satisfied" {
        let params = Params {
            status: args.status.unwrap_or_default(),
            crossover_rate: args.crossover_rate,
            p_monotone: args.p_monotone,
            steering: args.steering,
            rules: args.rules,
            demotion: args.demotion,
            archive: args.archive,
            archive_parents: args.archive_parents,
            semantic_dedup: args.semantic_dedup,
            mutate_first: args.mutate_first,
            vocabulary: Vec::from_iter(used).leak(),
            spent: Some(&LIVE.spent),
            ..Params::new(args.generations, args.population)
        };
        let mut rng = Rng::new(args.seed);
        let mut counter = Counter::new(&phi, oracle.semantics(), SEARCH_LIMITS)
            .with_side(args.side)
            .with_objectives(args.objectives);
        set_cutoff(args.deadline.as_ref().map(|d| start + d.stop));
        let searched = Instant::now();
        let run = if args.random { random_search } else { search };
        let (population, counts, budget) = run(
            &phi,
            &mut oracle,
            &mut counter,
            &invariant,
            params,
            SEARCH_LIMITS,
            &mut rng,
        );
        search_wall = searched.elapsed().as_secs_f64();
        set_cutoff(args.deadline.as_ref().map(|d| start + d.end));
        stopped = match budget.stopped {
            true => "\"deadline\"",
            false => "\"generations\"",
        };
        grading = counts;
        budget_fields(&mut out, &budget, start);
        count_fields(&mut out, &counter.counts(), true);
        let best = population
            .iter()
            .filter(|s| !s.holds())
            .map(|s| s.objectives[0])
            .fold(0.0, f64::max);
        field(&mut out, "best_failing_status", &format!("{best:.6}"));
        let holding = population.iter().filter(|s| s.holds()).count();
        field(&mut out, "holding", &holding.to_string());
        let mut head = out.clone();
        field(&mut head, "search_wall", &format!("{search_wall:.3}"));
        LIVE.set_head(&head);
        let gated = Instant::now();
        let (outcome, climbed) = if args.climb {
            gate_climbed(
                &phi,
                &population,
                &invariant,
                &mut oracle,
                &mut counter,
                args.rules,
                GATE_LIMITS,
                SEARCH_LIMITS,
            )
        } else {
            let outcome = gate(
                &phi,
                &population,
                &invariant,
                &mut oracle,
                &mut counter,
                GATE_LIMITS,
                SEARCH_LIMITS,
            );
            (outcome, ClimbCounts::default())
        };
        gate_wall = gated.elapsed().as_secs_f64();
        field(&mut out, "climb_steps", &climbed.steps.to_string());
        field(&mut out, "climb_checked", &climbed.checked.to_string());
        field(&mut out, "climb_pairs", &climbed.pairs.to_string());
        field(&mut out, "climb_refuted", &climbed.refuted.to_string());
        field(
            &mut out,
            "climb_site_pairs",
            &climbed.site_pairs.to_string(),
        );
        field(
            &mut out,
            "climb_site_skipped",
            &climbed.site_skipped.to_string(),
        );
        cut = outcome.cut;
        spent = budget;
        let semantics = oracle.semantics();
        repairs = repairs_json(&outcome.repairs, &trivial_at_start, semantics);
        field(&mut out, "gate_errors", &errors_json(&outcome.errors));
        field(
            &mut out,
            "pruning_pairs",
            &outcome.pruning_pairs.to_string(),
        );
        field(
            &mut out,
            "pruning_refuted",
            &outcome.pruning_refuted.to_string(),
        );
        field(
            &mut out,
            "phi_unsatisfiable",
            &outcome.phi_unsatisfiable.to_string(),
        );
        let before = match &outcome.before_climb {
            Some((before, time)) => format!(
                "{{\"repairs\":{},\"gate_errors\":{},\"pruning_pairs\":{},\"pruning_refuted\":{},\"gate_wall\":{:.3}}}",
                repairs_json(&before.repairs, &trivial_at_start, semantics),
                errors_json(&before.errors),
                before.pruning_pairs,
                before.pruning_refuted,
                time.as_secs_f64(),
            ),
            None => "null".to_string(),
        };
        field(&mut out, "pre_climb", &before);
    }
    field(&mut out, "repairs", &repairs);
    field(&mut out, "stopped_by", stopped);
    if let Some(deadline) = &args.deadline {
        field(&mut out, "deadline", &deadline.json(&spent, &cut));
    }
    oracle_fields(&mut out, &oracle.counters(), &grading);
    report(&oracle.backend().inner, &mut out);
    field(&mut out, "search_wall", &format!("{search_wall:.3}"));
    field(&mut out, "gate_wall", &format!("{gate_wall:.3}"));
    field(&mut out, "wall", &seconds(start.elapsed()));
    LIVE.print(out);
    Ok(())
}

/// The fields of what the search bred and when, on the clock of `start`.
fn budget_fields(out: &mut String, budget: &Budget, start: Instant) {
    field(out, "bred", &budget.bred.to_string());
    field(out, "scored", &budget.scored.to_string());
    field(out, "archive_size", &budget.archive.to_string());
    let times: Vec<String> = (budget.progress.iter())
        .map(|p| format!("{:.3}", (p.time - start).as_secs_f64()))
        .collect();
    let holders: Vec<String> = (budget.progress.iter())
        .map(|p| p.holders.to_string())
        .collect();
    field(out, "generation_times", &format!("[{}]", times.join(",")));
    field(
        out,
        "generation_holders",
        &format!("[{}]", holders.join(",")),
    );
    let first = budget.progress.iter().position(|p| p.holders > 0);
    let or_null = |x: Option<String>| x.unwrap_or("null".to_string());
    field(
        out,
        "first_holder_generation",
        &or_null(first.map(|g| g.to_string())),
    );
    field(
        out,
        "first_holder_time",
        &or_null(first.map(|g| times[g].clone())),
    );
    field(out, "demoted", &budget.demotion.demoted.to_string());
    field(out, "demotion_pairs", &budget.demotion.pairs.to_string());
}

/// The fields of the counter's work. `count_wait` is `null` unless the
/// search has `ended`.
fn count_fields(out: &mut String, k: &Counts, ended: bool) {
    field(out, "count_time", &seconds(k.time));
    let wait = match ended {
        true => seconds(k.wait),
        false => "null".to_string(),
    };
    field(out, "count_wait", &wait);
    field(out, "count_failures", &k.failures.to_string());
}

/// The fields of the oracle's and the grader's counters.
fn oracle_fields(out: &mut String, c: &Counters, grading: &GradeCounts) {
    for (name, value) in [
        ("queries", c.queries),
        ("memo_hits", c.memo_hits),
        ("lasso_hits", c.lasso_hits),
        ("implication_hits", c.implication_hits),
        ("spot_calls", c.spot_calls),
        ("backend_calls", c.backend_calls),
        ("backend_unknowns", c.backend_unknowns),
        ("rescores", grading.rescores),
        ("evaluations", grading.evaluations),
        ("lassos", grading.lassos as u64),
        ("refuting", grading.refuting as u64),
    ] {
        field(out, name, &value.to_string());
    }
    for (name, time) in [
        ("backend_time", c.backend_time),
        ("spot_time", c.spot_time),
        ("lasso_time", c.lasso_time),
    ] {
        field(out, name, &format!("{:.3}", time.as_secs_f64()));
    }
    field(
        out,
        "grade_time",
        &format!("{:.4}", grading.time.as_secs_f64()),
    );
}

/// `time` in seconds, to the millisecond.
fn seconds(time: Duration) -> String {
    format!("{:.3}", time.as_secs_f64())
}

/// `repairs` as a JSON array, each marked with whether `trivial_at_start`,
/// I ∧ Init, implies it when that was found, in one batch. A batch that the
/// deadline cut leaves the mark out, since it would read as "not trivial".
fn repairs_json(
    repairs: &[Repair],
    trivial_at_start: &Option<Formula>,
    semantics: Semantics,
) -> String {
    let flags: Vec<Option<bool>> = match trivial_at_start {
        Some(both) => {
            let pairs: Vec<(&Formula, &Formula)> =
                repairs.iter().map(|r| (both, &r.formula)).collect();
            let calls = cut_calls();
            let (proved, _) = implications_each(&pairs, semantics, GATE_LIMITS);
            let cut = cut_calls() > calls;
            (proved.into_iter()).map(|p| (!cut).then_some(p)).collect()
        }
        None => vec![None; repairs.len()],
    };
    let number = |x: Option<f64>| x.map_or("null".to_string(), |x| format!("{x:.6e}"));
    let mut out = String::from("[");
    for (i, (repair, flag)) in repairs.iter().zip(flags).enumerate() {
        let drift = repair.drift;
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"formula\":{},\"simplified\":{},\"similarity\":{:.6},\"semantic\":{:.6},\"vacuous\":{},\"weakening\":{},\"kept\":{},\"share\":{}",
            json(&repair.formula.to_string()),
            json(&repair.simplified),
            repair.similarity,
            repair.semantic,
            repair.vacuity.subformulae.len(),
            repair.weakening,
            number(drift.map(|d| d.kept)),
            number(drift.map(|d| d.share)),
        );
        if let Some(flag) = flag {
            let _ = write!(out, ",\"initial_trivial\":{flag}");
        }
        out.push('}');
    }
    out.push(']');
    out
}

/// `errors` as a JSON array of strings.
fn errors_json(errors: &[String]) -> String {
    let errors: Vec<String> = errors.iter().map(|e| json(e)).collect();
    format!("[{}]", errors.join(","))
}

/// A back end that writes each formula it is asked to `log`, one per line,
/// before it asks `inner`.
struct Logged<B> {
    inner: B,
    log: Option<std::io::BufWriter<std::fs::File>>,
}

impl<B: Backend> Backend for Logged<B> {
    fn check(&mut self, formula: &Formula) -> Verdict {
        if let Some(log) = &mut self.log {
            // A log that cannot be written stops the run, so no replay
            // reads a short log as a whole one.
            writeln!(log, "{formula}")
                .and_then(|()| log.flush())
                .expect("the query log");
        }
        self.inner.check(formula)
    }

    fn semantics(&self) -> Semantics {
        self.inner.semantics()
    }

    fn runs(&self) -> Option<&[Lasso]> {
        self.inner.runs()
    }
}

/// The abstraction's counts, as JSON fields.
fn report_abstraction(backend: &Abstraction, out: &mut String) {
    let n = backend.counts();
    for (name, value) in [
        ("abstract_proofs", n.abstract_proofs),
        ("abstract_checks", n.abstract_checks),
        ("abstractions", n.abstractions),
        ("kept_components", n.kept_components as u64),
        ("components", backend.components() as u64),
        ("abstract_states", n.abstract_states as u64),
    ] {
        field(out, name, &value.to_string());
    }
    let time = n.abstract_time.as_secs_f64();
    field(out, "abstract_time", &format!("{time:.3}"));
}

/// Appends `"name":value,` to a JSON object under construction.
fn field(out: &mut String, name: &str, value: &str) {
    let _ = write!(out, "\"{name}\":{value},");
}

/// `text` as a JSON string.
fn json(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
