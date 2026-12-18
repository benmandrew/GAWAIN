#!/usr/bin/env python3
"""Run the binary-against-graded ablation.

Every instance of DIR/instances.tsv (from bench/graded_prep.py) runs under
every arm and seed, JOBS at a time, one search_bench process per run. A run
writes DIR/runs/<name>-<arm>-<seed>.json, or <...>.err with its stderr when
it prints no JSON line (a timeout or a crash). At its cap a run gets SIGTERM,
on which search_bench prints a line of the counters so far, and SIGKILL
GRACE seconds later. That line goes to DIR/runs/<...>.killed beside the
.err: it has no repairs to read, so it is kept out of the *.json files that
every analysis script reads as finished runs. A run whose JSON exists is
skipped, so the script resumes. Runs are ordered seed-major with the arms
interleaved, so a partial sweep stays paired.

The budget is fixed for every instance: by default 30 generations of 40
(`--budget GxP` sets another), 120 s and 4 GB per back-end call, and
3600 s and 8 GB per run (`--run-timeout` and `--memory-gb` set others,
for a larger budget or a rerun of the runs a cap killed). `--out` names the directory under DIR that
takes the results (default `runs`). Each run sits in its
own systemd scope when `systemd-run --user` works, and under `ulimit -v`
otherwise. The script stops before the first run unless the `ltlfilt` on
PATH is Spot 2.15.1: an older Spot lacks `--satisfiable`, so the output
gate fails on every run and the runs report no repairs. It also stops
unless `ltlf2dfa` is on PATH, since the oracle decides LTLf implications
with it.

The arms are `binary`, `graded` (option B), `feasible` (B with every
proved candidate ranked first), `reserve4` and `reserve2` (feasible with a
quarter or a half of the population kept for unproved candidates) and
`forced` (binary, searching
degenerate instances too, for the CEGIW case studies), and `initflag`,
`initfilter` and their `forced-` twins for the initial-state check
(bench/initial_stats.py), `default` and `forced-default` for the
evaluation (docs/dev/evaluation.md), and `mutation` and `forced-mutation`
for its random-mutation baseline, `rejected` for the similarity counted
over the negations, `crossover-0`, `crossover-0.5`, `crossover-0.9`, `monotone-0`,
`monotone-0.5`, `monotone-0.75` and `rates-0.5` (both rates 0.5) for the
operator-rate sweep, `weakening` for the
weakening filter, which is search_bench's default, and `mutation-weakening`,
`tuned`, `mutation-tuned`, `monotone-1` and `weaken-walk` for the headline
rerun with the filter on, and `tuned-ordered`, `tuned-gated`,
`tuned-demotion`, `tuned-climb` and `tuned-order` (all four) for the order
arms of docs/dev/order-search.md, and `mutation-climb`, the random-mutation
baseline with the climb, to pair with `tuned-climb`, `climb-only`, one
generation of weakenings of φ and the climb, and `tuned-explicit`,
`tuned` without the localisation abstraction that the explicit back end
puts in front by default (same verdicts, so it measures wall time only;
"Localisation abstraction" in docs/dev/oracle.md), `tuned-noinit` and
`mutation-noinit`, the headline arms with the initial-state filter off
(`--initial ignore`), `tuned-strength` and `mutation-strength` for the
strength-only objective, `tuned-axes`, `mutation-axes`, `tuned-archive` and
`tuned-axes-archive` for the strength and closeness objectives and the
GA's holder archive, `tuned-dedup` and `tuned-axes-dedup` for semantic
deduplication, `tuned-feed` and `tuned-axes-feed` for parents drawn from
the archive ("Crowding" in docs/dev/search.md),
`tuned-gated-mutate-first` and `tuned-axes-feed-mutate-first` for mutation
before crossover ("Breeding order" in docs/dev/search.md), and `tuned-log`, `tuned` writing each back-end
query to <run>.queries for examples/abstraction_replay.rs, and `repair` for
repair mode; see ARMS. The `random` and
`states` arms of the ablation ran from commit `ddd9648` (tag `archive/graded-arms`),
whose code was removed; see "Graded status" in `docs/dev/search.md`.

usage: graded_run.py DIR JOBS --seeds 1-10 --arms binary,graded
                     [--budget 30x40] [--out runs] [--memory-gb 8] [--run-timeout 3600]
                     [--bin PATH]
                     [--filter REGEX]
"""
import argparse
import concurrent.futures as cf
import csv
import json
import re
import shutil
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPOT = '2.15.1'
# Seconds between SIGTERM at a run's cap and SIGKILL.
GRACE = 30
# The search_bench flags of each arm. The arms measured before the
# initial-state filter became the default keep `--initial ignore`, so they
# reproduce that part of their recorded configuration.
#
# Repair mode is now search_bench's only mode: the `--weakening` filter,
# `--output` and `--degenerate` are gone, every instance but a satisfied
# one is searched, and every arm below reports repairs. So the names stay
# but several arms now run the same flags: `forced`, `forced-initflag`,
# `forced-initfilter`, `forced-default`, `forced-mutation`, `forced-tuned`
# and `forced-mutation-tuned` match the arm without `forced-` (`binary` for
# `forced`); `default`, `weakening` and `repair` match; and `mutation` and
# `mutation-weakening` match. Every result recorded under these names was
# measured in weakening mode.
TUNED = ['--status', 'binary', '--monotone-share', '0.75']
ARMS = {
    'binary': ['--status', 'binary', '--initial', 'ignore'],
    'graded': ['--status', 'graded', '--initial', 'ignore'],
    # The binary arm searching degenerate instances too, for the CEGIW
    # case studies (bench/baselines_cegiw.py).
    'forced': ['--status', 'binary', '--initial', 'ignore'],
    'feasible': ['--status', 'graded-feasible', '--initial', 'ignore'],
    'reserve4': ['--status', 'graded-reserve-4', '--initial', 'ignore'],
    'reserve2': ['--status', 'graded-reserve-2', '--initial', 'ignore'],
    # Binary with the initial-state predicate: `initflag` only marks the
    # repairs that I ∧ Init implies, `initfilter` drops them in the loop
    # and the gate. The `forced-` arms search degenerate instances too.
    'initflag': ['--status', 'binary', '--initial', 'flag'],
    'initfilter': ['--status', 'binary', '--initial', 'filter'],
    'forced-initflag': ['--status', 'binary', '--initial', 'flag'],
    'forced-initfilter': ['--status', 'binary', '--initial', 'filter'],
    # The evaluation's configuration: binary status with the initial-state
    # filter (docs/dev/evaluation.md), measured before the weakening filter.
    'default': ['--status', 'binary'],
    # search_bench's defaults: `default` with the weakening filter, so a
    # candidate that holds but that φ is not proved to imply scores status
    # 0 ("Keeping the search on weakenings" in docs/dev/search.md).
    'weakening': ['--status', 'binary'],
    'forced-default': ['--status', 'binary'],
    # The random-mutation baseline: binary status and the default
    # initial-state filter, with no selection during the run
    # ("Random-mutation baseline" in docs/dev/search.md). `forced-mutation`
    # searches degenerate instances too, for the CEGIW case studies.
    'mutation': ['--status', 'binary', '--search', 'random'],
    'forced-mutation': ['--status', 'binary', '--search', 'random'],
    # The default with the model-counting similarity counted over the
    # negations ("Rejected side" in docs/dev/search.md).
    'rejected': ['--status', 'binary', '--semantic', 'rejected'],
    # The default with one operator rate moved off PEREDUR's default
    # (crossover 0.1, monotone share 0.25), for the rate sweep.
    'crossover-0': ['--status', 'binary', '--crossover-rate', '0'],
    'crossover-0.5': ['--status', 'binary', '--crossover-rate', '0.5'],
    'monotone-0': ['--status', 'binary', '--monotone-share', '0'],
    'monotone-0.5': ['--status', 'binary', '--monotone-share', '0.5'],
    'crossover-0.9': ['--status', 'binary', '--crossover-rate', '0.9'],
    'monotone-0.75': ['--status', 'binary', '--monotone-share', '0.75'],
    'rates-0.5': ['--status', 'binary', '--crossover-rate', '0.5', '--monotone-share', '0.5'],
    # The headline rerun with the weakening filter on: random mutation at
    # PEREDUR's rates, both searches at the sweep's best monotone share,
    # the GA with every mutation monotone, and `weaken-walk`, a random
    # search with no crossover whose every mutation weakens, so every
    # candidate is a weakening of φ.
    'mutation-weakening': ['--status', 'binary', '--search', 'random'],
    'tuned': TUNED,
    'mutation-tuned': ['--status', 'binary', '--search', 'random', '--monotone-share', '0.75'],
    # The two headline arms searching degenerate instances too, for the
    # CEGIW case studies and the precedes set.
    'forced-tuned': ['--status', 'binary', '--monotone-share', '0.75'],
    'forced-mutation-tuned': ['--status', 'binary', '--search', 'random',
                              '--monotone-share', '0.75'],
    'monotone-1': ['--status', 'binary', '--monotone-share', '1'],
    'weaken-walk': ['--status', 'binary', '--search', 'random', '--crossover-rate', '0',
                    '--monotone-share', '1', '--monotone-direction', 'weaken'],
    # Repair mode, before it became the only mode: the gate reports any
    # maximal holder that is not valid, weakening or not ("Repair mode" in
    # docs/dev/search.md).
    'repair': ['--status', 'binary'],
    # `tuned` with one order feature on, and with all four
    # ("PEREDUR's order features" in docs/dev/order-search.md).
    'tuned-ordered': TUNED + ['--rules', 'ordered'],
    'tuned-gated': TUNED + ['--monotone-direction', 'gated'],
    'tuned-demotion': TUNED + ['--demotion', 'on'],
    'tuned-climb': TUNED + ['--climb', 'on'],
    'tuned-order': TUNED + ['--rules', 'ordered', '--monotone-direction', 'gated',
                            '--demotion', 'on', '--climb', 'on'],
    # The climb runs in the gate, which the baseline shares, so the GA's lead
    # over random mutation is measured with it on both sides too.
    'mutation-climb': ['--status', 'binary', '--search', 'random', '--monotone-share', '0.75',
                       '--climb', 'on'],
    # One generation of one-step weakenings of φ, then the gate's climb; the
    # baseline for "does the GA add anything beyond the climb".
    'climb-only': ['--status', 'binary', '--search', 'random', '--generations', '1',
                   '--population', '40', '--crossover-rate', '0', '--monotone-share', '1',
                   '--monotone-direction', 'weaken', '--climb', 'on'],
    # `tuned` without the localisation abstraction, for the explicit RERS
    # instances only: it gives the same verdicts, so only times change.
    # Runs of `tuned` on RERS before the abstraction became the default
    # match this arm.
    'tuned-explicit': TUNED + ['--abstraction', 'off'],
    # The headline arms with the initial-state filter off, for the critique's
    # initial-state check.
    'tuned-noinit': TUNED + ['--initial', 'ignore'],
    'mutation-noinit': ['--status', 'binary', '--search', 'random', '--monotone-share', '0.75',
                        '--initial', 'ignore'],
    # The semantic objective as strength alone, with no pull towards φ, to test
    # whether the similarity objective is why random mutation beats the GA on
    # strength in repair mode.
    'tuned-strength': TUNED + ['--semantic', 'strength'],
    'mutation-strength': ['--status', 'binary', '--search', 'random', '--monotone-share', '0.75',
                          '--semantic', 'strength'],
    # The search objectives as the evaluation's two axes, strength and
    # closeness (1 - share), with syntax ("Axes and archive" in
    # docs/dev/search.md). Random search reads them only in its final cut.
    'tuned-axes': TUNED + ['--objectives', 'axes'],
    'mutation-axes': ['--status', 'binary', '--search', 'random', '--monotone-share', '0.75',
                      '--objectives', 'axes'],
    # The GA pooling its final population with every distinct holder it saw,
    # as random search cuts its archive, alone and with the axes.
    'tuned-archive': TUNED + ['--archive', 'on'],
    'tuned-axes-archive': TUNED + ['--objectives', 'axes', '--archive', 'on'],
    # One member per semantic class at selection, under either objective
    # set ("Crowding" in docs/dev/search.md).
    'tuned-dedup': TUNED + ['--semantic-dedup', 'on'],
    # Half the parents drawn from the holder archive, which is also pooled
    # at the end, under either objective set ("Crowding").
    'tuned-feed': TUNED + ['--archive', 'on', '--archive-parents', '0.5'],
    'tuned-axes-feed': TUNED + ['--objectives', 'axes', '--archive', 'on',
                                '--archive-parents', '0.5'],
    'tuned-axes-dedup': TUNED + ['--objectives', 'axes', '--semantic-dedup', 'on'],
    # Mutation before crossover, with a distinct partner, on the gated arm,
    # whose gate then reads every parent, and on the best crowding arm
    # ("Breeding order" in docs/dev/search.md).
    'tuned-gated-mutate-first': TUNED + ['--monotone-direction', 'gated',
                                         '--mutate-first', 'on'],
    'tuned-axes-feed-mutate-first': TUNED + ['--objectives', 'axes', '--archive', 'on',
                                             '--archive-parents', '0.5',
                                             '--mutate-first', 'on'],
    # `tuned` writing every back-end query to <run>.queries, for
    # examples/abstraction_replay.rs.
    'tuned-log': TUNED + ['--log-queries', '{log}'],
}


def seeds(text):
    lo, _, hi = text.partition('-')
    return list(range(int(lo), int(hi or lo) + 1))


def scoped(gb):
    """The prefix that caps a run's memory."""
    try:
        ok = subprocess.run(['systemd-run', '--user', '--scope', '-q', '-p', 'MemoryMax=1G',
                             'true'], capture_output=True, timeout=30).returncode == 0
    except (OSError, subprocess.TimeoutExpired):
        ok = False
    if ok:
        return ['systemd-run', '--user', '--scope', '-q', '-p', f'MemoryMax={gb}G',
                '-p', 'MemorySwapMax=0']
    return ['prlimit', f'--as={gb << 30}']


def run(job, d, out, budget, binary, prefix, limit):
    row, seed, arm = job
    base = f"{row['name']}-{arm}-{seed}"
    json_path, err_path = out / f'{base}.json', out / f'{base}.err'
    killed_path = out / f'{base}.killed'
    if json_path.exists():
        return 'skip'
    args = [binary, '--backend', row['backend'], '--model', str(d / row['model']),
            '--seed', str(seed), '--generations', budget[0], '--population', budget[1],
            '--timeout', '120', '--memory-mb', '4096']
    args += [a.replace('{log}', str(out / f'{base}.queries')) for a in ARMS[arm]]
    for flag, key in (('--atoms', 'atoms'), ('--ltl', 'phi'), ('--property', 'property')):
        if row[key]:
            args += [flag, row[key]]
    start = time.time()
    try:
        r = subprocess.run(prefix + ['nice', '-n', '10', 'timeout', '-k', str(GRACE), str(limit)] + args,
                           capture_output=True, text=True, timeout=limit + GRACE + 60)
        stdout, stderr = r.stdout, r.stderr
    except subprocess.TimeoutExpired:
        stdout, stderr = '', 'killed by the runner\n'
    line = stdout.strip().splitlines()[-1] if stdout.strip() else ''
    if line.startswith('{'):
        if json.loads(line).get('stopped_by') != 'killed':
            json_path.write_text(line + '\n')
            err_path.unlink(missing_ok=True)
            killed_path.unlink(missing_ok=True)
            return 'ok'
        killed_path.write_text(line + '\n')
    err_path.write_text(f'{stderr}\nno result after {time.time() - start:.0f} s\n')
    return 'error'


def main():
    p = argparse.ArgumentParser()
    p.add_argument('dir')
    p.add_argument('jobs', type=int)
    p.add_argument('--seeds', default='1-10')
    p.add_argument('--arms', default='binary,graded')
    p.add_argument('--bin', default=str(HERE.parent / 'target/release/search_bench'))
    p.add_argument('--filter', default='.')
    p.add_argument('--budget', default='30x40')
    p.add_argument('--out', default='runs')
    p.add_argument('--memory-gb', type=int, default=8)
    p.add_argument('--run-timeout', type=int, default=3600)
    a = p.parse_args()
    version = subprocess.run(['ltlfilt', '--version'], capture_output=True, text=True).stdout
    if f'(spot) {SPOT}' not in version.splitlines()[0]:
        raise SystemExit(f'ltlfilt on PATH is {version.splitlines()[0]!r}, not Spot {SPOT}')
    if not shutil.which('ltlf2dfa'):
        raise SystemExit('ltlf2dfa is not on PATH')
    d = Path(a.dir).resolve()
    out = d / a.out
    out.mkdir(exist_ok=True)
    budget = a.budget.split('x')
    rows = [r for r in csv.DictReader(open(d / 'instances.tsv'), delimiter='\t')
            if re.search(a.filter, r['name'])]
    jobs = [(r, s, arm) for s in seeds(a.seeds) for r in rows for arm in a.arms.split(',')]
    prefix = scoped(a.memory_gb)
    done = {}
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for status in pool.map(lambda j: run(j, d, out, budget, a.bin, prefix, a.run_timeout), jobs):
            done[status] = done.get(status, 0) + 1
    print(done)


if __name__ == '__main__':
    main()
