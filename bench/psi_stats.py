#!/usr/bin/env python3
"""Compare each run's repairs on a trace set with the set's source formula ψ.

A trace-set instance (docs/dev/trace-sets.md) carries ψ, the formula its
traces were labelled by: ψ holds on every positive and fails on every
negative. ψ is a reference answer that the search never sees, and nothing
here assumes that φ implies a repair or that a repair is related to ψ.

Reads DIR/instances.tsv, the `.trace` files it names and DIR/RUNS/*.json
for the two arms A and B. For each repair it decides r ⇒ ψ and ψ ⇒ r
through bench/graded_stats.py (`ltlfilt` under LTL, `ltlf2dfa` under LTLf)
and its cache, OUT/implications.json, and gives the repair a relation to ψ:
`stronger` (r ⇒ ψ only), `equivalent`, `weaker` (ψ ⇒ r only),
`incomparable`, or `undecided` when either direction timed out. It also
evaluates the repair on every negative trace (bench/ltl_tree.py), giving
the share of negatives it still rejects.

A run gets two relations. Over all its repairs, it is `stronger` when some
repair is stronger than ψ, else `equivalent` when one is equivalent, else
`weaker` when all are weaker, else `undecided` when the rest are
undecided, else `incomparable`, as in bench/traces_run.py. Its best repair
is the one with the highest semantic similarity (then syntactic), and its
relation is that repair's. A run is *at least as strong as ψ* when its
relation is `stronger` or `equivalent`. Its negatives figure is the share
the best repair rejects, and the most any of its repairs rejects.

Writes OUT/psi-runs.csv (one row per run) and OUT/psi-instances.csv (one
row per instance and arm), and prints, per arm, the relation counts over
all runs and over runs with a repair, then A against B over the instances,
paired by instance as bench/graded_stats.py pairs them: the share of runs
at least as strong as ψ (all repairs, best repair; runs without a repair
count as not) and the median share of negatives rejected over the runs
with a repair (best, most). Each line gives the Hodges-Lehmann shift with
its exact 95% interval, the exact signed-rank p and the signs, A minus B.

Instances run in a process pool of at most 4 workers (`--jobs`), each
asking one `ltlfilt` or `ltlf2dfa` at a time. A worker dies with the main
process, since each leads its own process group and kills it when the
kernel signals the main process's death, and SIGINT or SIGTERM to the main
process kills every worker's group before it exits. Spot's limits are 120 s per batch and 10 s
per pair.

usage: psi_stats.py DIR OUT [--runs runs-30] [--arms tuned,mutation-tuned]
       [--filter REGEX] [--jobs 4]
"""
import argparse
import concurrent.futures as cf
import csv
import ctypes
import multiprocessing
import os
import re
import signal
import statistics
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import graded_stats as G  # noqa: E402
import ltl_tree as T  # noqa: E402

G.BATCH_LIMIT, G.PAIR_LIMIT = 120, 10
MAX_JOBS = 4
KINDS = ['stronger', 'equivalent', 'weaker', 'incomparable', 'undecided']
AT_LEAST = {'stronger', 'equivalent'}


def relation(r_psi, psi_r):
    """A repair's relation to ψ from r ⇒ ψ and ψ ⇒ r (None if undecided)."""
    if r_psi is None or psi_r is None:
        return 'undecided'
    return {(True, True): 'equivalent', (True, False): 'stronger',
            (False, True): 'weaker', (False, False): 'incomparable'}[(r_psi, psi_r)]


def run_relation(kinds):
    """A run's relation over all its repairs' relations; None without one."""
    if not kinds:
        return None
    for k in ('stronger', 'equivalent'):
        if k in kinds:
            return k
    if all(k == 'weaker' for k in kinds):
        return 'weaker'
    if all(k in ('weaker', 'undecided') for k in kinds):
        return 'undecided'
    return 'incomparable'


def kill_group(*_):
    """Kills the calling worker's process group: itself and its Spot child."""
    os.killpg(0, signal.SIGKILL)


def die_with_parent(parent):
    """Worker initialiser. The worker leads its own process group, which its
    Spot child joins, and kills that group on SIGTERM, which the kernel
    sends when the main process dies (PR_SET_PDEATHSIG)."""
    os.setpgrp()
    signal.signal(signal.SIGTERM, kill_group)
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    ctypes.CDLL(None, use_errno=True).prctl(1, signal.SIGTERM)
    if os.getppid() != parent:
        kill_group()


def interrupt(*_):
    raise KeyboardInterrupt


def measure(job):
    """One instance in a worker: the verdicts asked of Spot, each distinct
    repair's relation to ψ, and the share of negatives it rejects."""
    model, finite, formulas, known = job
    _, atoms, psi, _, neg = T.read_trace_set(model)
    pairs = [p for f in formulas for p in ((f, psi), (psi, f))]
    todo = [p for p in pairs if p not in known]
    asked = dict(zip(todo, G.implications_uncached(todo, finite)))
    verdict = {**known, **asked}
    trees = T.parse_all(formulas)
    rejected = {f: sum(not T.holds(t, w, atoms, finite) for w in neg) / len(neg)
                for f, t in zip(formulas, trees)}
    kind = {f: relation(verdict[(f, psi)], verdict[(psi, f)]) for f in formulas}
    return asked, kind, rejected


def main(argv):
    p = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    p.add_argument('dir', type=Path)
    p.add_argument('out', type=Path)
    p.add_argument('--runs', default='runs-30')
    p.add_argument('--arms', default='tuned,mutation-tuned', help='A,B: A is tested against B')
    p.add_argument('--filter', default='', help='only instances whose name this regex matches')
    p.add_argument('--jobs', type=int, default=MAX_JOBS)
    args = p.parse_args(argv)
    arm_a, arm_b = args.arms.split(',')
    jobs_n = min(args.jobs, MAX_JOBS)
    rows = [r for r in csv.DictReader(open(args.dir / 'instances.tsv'), delimiter='\t')
            if re.search(args.filter, r['name'])]
    family = {r['name']: r['family'] for r in rows}
    by = G.read_runs(args.dir / args.runs, family)
    names = [r['name'] for r in rows if (r['name'], arm_a) in by and (r['name'], arm_b) in by]
    seeds = {n: sorted(set(by[(n, arm_a)]) & set(by[(n, arm_b)])) for n in names}
    info = {r['name']: r for r in rows}
    args.out.mkdir(parents=True, exist_ok=True)
    cache = args.out / 'implications.json'

    jobs = {}
    psis = {}
    for n in names:
        model = str(args.dir / info[n]['model'])
        psis[n] = T.read_trace_set(model)[2]
        finite = info[n].get('semantics') == 'finite'
        formulas = sorted({x['formula'] for arm in (arm_a, arm_b) for s in seeds[n]
                           for x in by[(n, arm)][s]})
        jobs[n] = [model, finite, formulas]
    wanted = {(info[n].get('semantics') == 'finite', x, y)
              for n in names for f in jobs[n][2] for x, y in ((f, psis[n]), (psis[n], f))}
    G.load_cache(cache, want=lambda *key: key in wanted)
    for n in names:
        finite = jobs[n][1]
        jobs[n].append({(x, y): G.CACHE[(finite, x, y)]
                        for f in jobs[n][2] for x, y in ((f, psis[n]), (psis[n], f))
                        if (finite, x, y) in G.CACHE})

    results = {}
    ctx = multiprocessing.get_context('spawn')
    pool = cf.ProcessPoolExecutor(jobs_n, mp_context=ctx, initializer=die_with_parent,
                                  initargs=(os.getpid(),))
    previous = [signal.signal(sig, interrupt) for sig in (signal.SIGINT, signal.SIGTERM)]
    try:
        # The largest instances first, so that the pool ends together.
        order = sorted(names, key=lambda n: -len(jobs[n][2]))
        futures = {pool.submit(measure, tuple(jobs[n])): n for n in order}
        for done, fut in enumerate(cf.as_completed(futures), 1):
            n = futures[fut]
            asked, kind, rejected = fut.result()
            finite = jobs[n][1]
            for (x, y), v in asked.items():
                G.CACHE[(finite, x, y)] = v
            results[n] = (kind, rejected)
            print(f'[{done}/{len(names)}] {n}: {len(jobs[n][2])} repairs, '
                  f'{len(asked)} pairs asked', file=sys.stderr, flush=True)
            G.save_cache(cache, every=600)
    except BaseException:
        # SIGINT or SIGTERM: each worker's group goes, Spot child and all.
        for proc in list((pool._processes or {}).values()):
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        pool.shutdown(wait=False, cancel_futures=True)
        G.save_cache(cache)
        raise
    finally:
        for sig, handler in zip((signal.SIGINT, signal.SIGTERM), previous):
            signal.signal(sig, handler)
    pool.shutdown()
    G.save_cache(cache)
    report(names, family, seeds, by, results, (arm_a, arm_b), args.out)


def report(names, family, seeds, by, results, arms, out):
    run_rows, inst_rows = [], []
    for n in names:
        kind, rejected = results[n]
        for arm in arms:
            mine = []
            for s in seeds[n]:
                reps = by[(n, arm)][s]
                row = {'instance': n, 'family': family[n], 'arm': arm, 'seed': s,
                       'repairs': len(reps), 'relation': '', 'best_relation': '',
                       'best_rejected': '', 'most_rejected': ''}
                if reps:
                    top = G.best_repair(reps)['formula']
                    row.update(relation=run_relation([kind[x['formula']] for x in reps]),
                               best_relation=kind[top], best_rejected=rejected[top],
                               most_rejected=max(rejected[x['formula']] for x in reps))
                mine.append(row)
            run_rows += mine
            found = [r for r in mine if r['repairs']]
            inst_rows.append({
                'instance': n, 'family': family[n], 'arm': arm, 'runs': len(mine),
                'found': len(found),
                'at_least': sum(r['relation'] in AT_LEAST for r in mine) / len(mine),
                'best_at_least': sum(r['best_relation'] in AT_LEAST for r in mine) / len(mine),
                'best_rejected': statistics.median(r['best_rejected'] for r in found)
                if found else None,
                'most_rejected': statistics.median(r['most_rejected'] for r in found)
                if found else None})
    for fname, data in (('psi-runs.csv', run_rows), ('psi-instances.csv', inst_rows)):
        with open(out / fname, 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=list(data[0]))
            w.writeheader()
            w.writerows(data)

    distinct = Counter(k for n in names for k in results[n][0].values())
    print(f'{len(names)} instances; distinct repairs against ψ: '
          + ', '.join(f'{k} {distinct[k]}' for k in KINDS))
    for arm in arms:
        mine = [r for r in run_rows if r['arm'] == arm]
        found = [r for r in mine if r['repairs']]
        print(f'\n{arm}: {len(mine)} runs, {len(found)} with a repair')
        for col, label in (('relation', 'all repairs'), ('best_relation', 'best repair')):
            c = Counter(r[col] for r in found)
            print(f'  {label}: ' + ', '.join(
                f'{k} {c[k]} ({c[k] / len(found):.3f})' for k in KINDS)
                + f'; at least as strong as ψ {sum(c[k] for k in AT_LEAST)} '
                f'({sum(c[k] for k in AT_LEAST) / len(found):.3f} of runs with a repair)')
        anyrun = sum(any(r['relation'] in AT_LEAST for r in mine if r['instance'] == n)
                     for n in names)
        best_rej = [r['best_rejected'] for r in found]
        most_rej = [r['most_rejected'] for r in found]
        print(f'  instances with some run at least as strong as ψ: {anyrun}/{len(names)}')
        print(f'  negatives rejected, best repair: mean {statistics.mean(best_rej):.4f}, '
              f'median {statistics.median(best_rej):.4f}, all {sum(v == 1 for v in best_rej)}, '
              f'none {sum(v == 0 for v in best_rej)}; most by any repair: mean '
              f'{statistics.mean(most_rej):.4f}, all {sum(v == 1 for v in most_rej)}, '
              f'none {sum(v == 0 for v in most_rej)}')
    a, b = arms
    inst = {(r['instance'], r['arm']): r for r in inst_rows}
    print(f'\n{a} against {b}, paired by instance ({a} minus {b}):')
    for key, label in (('at_least', 'runs at least as strong as ψ, all repairs'),
                       ('best_at_least', 'runs at least as strong as ψ, best repair'),
                       ('best_rejected', 'median negatives rejected, best repair'),
                       ('most_rejected', 'median negatives rejected, most by any repair')):
        d = [inst[(n, a)][key] - inst[(n, b)][key] for n in names
             if inst[(n, a)][key] is not None and inst[(n, b)][key] is not None]
        print(f'  {label}: {G.describe(d)}')
    if G.HL_MISMATCH[0]:
        print(f'\n{G.HL_MISMATCH[0]} Hodges-Lehmann intervals disagree with the exact p at 0.05')


if __name__ == '__main__':
    main(sys.argv[1:])
