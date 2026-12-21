//! Finds every closest repair of one instance and prints one JSON line. See
//! `docs/dev/exact.md`.
//!
//! ```text
//! exact --dir bench/data/eval-traces --name NAME [--table FILE]
//!     [--tiers N] [--cost MAX] [--most N] [--budget SECS]
//!     [--timeout SECS] [--memory-mb MB]
//! ```
//!
//! `--table`, by default `instances.tsv` in `--dir`, has a row per instance
//! and names models in `--dir`. The search takes the formulas of edit cost 0,
//! 1, and so on from φ, and stops after `--tiers` costs that have a repair
//! (default 1), after `--cost` (default 4), once it has `--most`
//! formulas in memory (default 4 million), or after `--budget`. `--timeout` and
//! `--memory-mb` bound each back-end call (default 120 s and 4096 MB).
//!
//! `tiers` has a row per cost: `members` are the strongest repairs of that
//! cost that none of a lower cost implies, each as edited (`formula`) and in
//! a shorter spelling when there is one (`short`), and `undecided` counts the
//! formulas that the back end gave no verdict on. `status` is `exact` when
//! every formula up to the first cost with a repair was decided, so no
//! formula over the atoms that costs less is a repair, and `none` when no
//! repair was found. It is `bracket` when a limit or an unknown verdict
//! leaves room for a closer one. `init` is false when the letters that start
//! a run are not known, and then only a valid formula counts as trivial.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::{Duration, Instant};

use gawain::exact::repair::{Model as Known, Solver, Tier};
use gawain::instance::initial_letters;
use gawain::ltl::Formula;
use gawain::mcc::{properties, Net};
use gawain::oracle::abstraction::Abstraction;
use gawain::oracle::nuxmv::{exclusive_groups, Nuxmv};
use gawain::oracle::process::Limits;
use gawain::oracle::spin::Spin;
use gawain::oracle::tapaal::Tapaal;
use gawain::oracle::traces::TraceSet;
use gawain::oracle::{Backend, Oracle, Semantics, Valuation, Words};
use gawain::rers::Model;

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

struct Args {
    name: String,
    tiers: usize,
    cost: usize,
    most: usize,
    budget: Option<Duration>,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("exact: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let mut flags: HashMap<String, String> = HashMap::new();
    let mut rest = std::env::args().skip(1);
    while let Some(flag) = rest.next() {
        let value = rest.next().ok_or(format!("{flag} needs a value"))?;
        flags.insert(flag, value);
    }
    let mut take = |flag: &str| flags.remove(flag);
    let number = |flag: &str, value: Option<String>, or: usize| match value {
        Some(v) => v.parse().map_err(|e| format!("{flag}: {e}")),
        None => Ok(or),
    };
    let dir = PathBuf::from(take("--dir").ok_or("--dir is required")?);
    let limits = Limits {
        timeout: Duration::from_secs(number("--timeout", take("--timeout"), 120)? as u64),
        memory_bytes: (number("--memory-mb", take("--memory-mb"), 4096)? as u64) << 20,
    };
    let args = Args {
        name: take("--name").ok_or("--name is required")?,
        tiers: number("--tiers", take("--tiers"), 1)?,
        cost: number("--cost", take("--cost"), 4)?,
        most: number("--most", take("--most"), 4_000_000)?,
        budget: (take("--budget").map(|v| v.parse().map(Duration::from_secs_f64)))
            .transpose()
            .map_err(|e| format!("--budget: {e}"))?,
    };
    let table = take("--table").map_or(dir.join("instances.tsv"), PathBuf::from);
    if let Some(flag) = flags.keys().next() {
        return Err(format!("unknown flag {flag}"));
    }

    let start = Instant::now();
    let table = read(&table)?;
    let mut lines = table.lines().map(|l| l.split('\t'));
    let header: Vec<&str> = lines.next().ok_or("an empty instance table")?.collect();
    let row: HashMap<&str, &str> = lines
        .map(|cells| header.iter().copied().zip(cells).collect())
        .find(|row: &HashMap<&str, &str>| row.get("name") == Some(&args.name.as_str()))
        .ok_or(format!("no instance {}", args.name))?;
    let cell = |key: &str| row.get(key).copied().unwrap_or("");
    let model = dir.join(cell("model"));
    let path = model.to_string_lossy().into_owned();
    let atoms: Vec<String> = (cell("atoms").split(','))
        .filter(|a| !a.is_empty())
        .map(str::to_string)
        .collect();
    let names: BTreeSet<Arc<str>> = atoms.iter().map(|a| Arc::from(&**a)).collect();
    let phi = || {
        cell("phi")
            .parse::<Formula>()
            .map_err(|e| format!("phi: {e:?}"))
    };
    match cell("backend") {
        "traces" => {
            let set = TraceSet::parse(&read(&model)?)?;
            solve_on(&args, set, names, phi()?, Vec::new(), start)
        }
        "explicit" => {
            let model = Model::parse(&read(&model)?).map_err(|e| e.to_string())?;
            let kripke = model.explore().map_err(|e| e.to_string())?;
            let groups = vec![kripke.atoms().to_vec()];
            solve_on(
                &args,
                Abstraction::new(model, kripke, limits),
                names,
                phi()?,
                groups,
                start,
            )
        }
        "nuxmv" => {
            let groups = exclusive_groups(&read(&model)?);
            solve_on(
                &args,
                Nuxmv::new(&path, &atoms, limits),
                names,
                phi()?,
                groups,
                start,
            )
        }
        "spin" => {
            let backend = Spin::stepwise(&path, &atoms, limits)?;
            solve_on(&args, backend, names, phi()?, Vec::new(), start)
        }
        "tapaal" => {
            let id = cell("property");
            let exam = id.rsplit('-').nth(1).ok_or("not an MCC property id")?;
            let pnml = model.join("model.pnml");
            let net = Net::parse(&read(&pnml)?)?;
            let property = properties(&read(&model.join(format!("{exam}.xml")))?, &net)?
                .into_iter()
                .find(|p| p.id == id)
                .ok_or(format!("{id}: not in {exam}.xml"))?;
            // A fault row has its own formula over the property's atoms.
            let phi = match cell("phi") {
                "" => property.formula,
                _ => phi()?,
            };
            let backend = Tapaal::new(&pnml, net, property.atoms, limits);
            solve_on(&args, backend, names, phi, Vec::new(), start)
        }
        other => Err(format!("unknown back end {other:?}")),
    }
}

fn solve_on<B: Backend>(
    args: &Args,
    backend: B,
    mut atoms: BTreeSet<Arc<str>>,
    phi: Formula,
    groups: Vec<Vec<Arc<str>>>,
    start: Instant,
) -> Result<(), String> {
    atoms.extend(phi.atoms());
    let semantics = backend.semantics();
    let runs = backend.runs().unwrap_or_default().to_vec();
    let spot = Limits {
        timeout: Duration::from_secs(10),
        memory_bytes: 2 << 30,
    };
    let first = |run: &gawain::oracle::Lasso| -> Valuation {
        let letter = run.prefix().first().or(run.cycle().first());
        letter.map_or_else(Valuation::new, |l| {
            l.intersection(&atoms).cloned().collect()
        })
    };
    // Tiers 1 and 2 cost an exec, which a trace set does not need.
    let (mut oracle, initial) = if runs.is_empty() {
        let words = Words::sample(atoms.iter().map(|a| &**a), 1);
        let mut oracle = Oracle::new(backend, words, spot);
        let initial = initial_letters(&atoms, &mut oracle).unwrap_or_default();
        (oracle, initial)
    } else {
        let initial = runs.iter().map(first).collect();
        (Oracle::memo_only(backend), initial)
    };
    let known = Known {
        atoms: atoms.into_iter().collect(),
        semantics,
        groups,
        runs,
        initial,
    };
    let mut solver = Solver::new(&phi, &known, spot, |f| oracle.check(f))?;
    solver.deadline = args.budget.map(|budget| start + budget);
    solver.most = args.most;
    let mut tiers: Vec<(Tier, f64)> = Vec::new();
    let found = |tiers: &[(Tier, f64)]| tiers.iter().filter(|t| !t.0.members.is_empty()).count();
    while tiers.len() <= args.cost
        && found(&tiers) < args.tiers
        && tiers.last().is_none_or(|t| t.0.whole)
    {
        let tier = solver.tier();
        tiers.push((tier, start.elapsed().as_secs_f64()));
    }
    let stats = solver.stats;
    let closest = tiers.iter().position(|t| !t.0.members.is_empty());
    let decided = |t: &(Tier, f64)| t.0.whole && t.0.undecided.is_empty() && t.0.unsure == 0;
    let status = match closest {
        Some(cost) if tiers[..=cost].iter().all(decided) => "exact",
        None if tiers.iter().all(decided) => "none",
        _ => "bracket",
    };

    let finite = semantics == Semantics::Finite;
    let rows: Vec<String> = (tiers.iter())
        .map(|(tier, wall)| {
            let members: Vec<String> = (tier.members.iter())
                .map(|m| {
                    let text = json(&m.formula.to_string());
                    let (accepts, agrees) = (m.accepts, m.agrees);
                    let short = json(&m.short.to_string());
                    format!("{{\"formula\":{text},\"short\":{short},\"accepts\":{accepts:.4},\"agrees\":{agrees:.4}}}")
                })
                .collect();
            format!(
                "{{\"trees\":{},\"whole\":{},\"undecided\":{},\"unsure\":{},\"wall\":{wall:.3},\"members\":[{}]}}",
                tier.trees,
                tier.whole,
                tier.undecided.len(),
                tier.unsure,
                members.join(",")
            )
        })
        .collect();
    let names: Vec<String> = known.atoms.iter().map(|a| json(a)).collect();
    println!(
        "{{\"name\":{},\"status\":\"{status}\",\"cost\":{},\"semantics\":\"{}\",\"phi\":{},\"atoms\":[{}],\"init\":{},\"tiers\":[{}],\"meanings\":{},\"candidates\":{},\"implications\":{},\"checks\":{},\"backend_calls\":{},\"wall\":{:.3}}}",
        json(&args.name),
        closest.map_or("null".to_string(), |c| c.to_string()),
        if finite { "finite" } else { "infinite" },
        json(&phi.to_string()),
        names.join(","),
        !known.initial.is_empty(),
        rows.join(","),
        stats.meanings,
        stats.candidates,
        stats.implications,
        stats.checks,
        oracle.counters().backend_calls,
        start.elapsed().as_secs_f64(),
    );
    Ok(())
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
