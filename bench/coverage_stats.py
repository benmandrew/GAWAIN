#!/usr/bin/env python3
"""How much of the best known repairs each arm reaches.

Net subsumption compares two arms with each other. This compares each arm
with the union of all of them: per instance, every arm's repairs are pooled
over the seeds all the arms have run, the pools are joined, and the union
is reduced to its maximal set U, the strongest repairs any arm found (one
per equivalence class, bench/graded_stats.py `maximal`). An arm reaches a
member u of U when one of its own repairs is u, equivalent to it or
stronger than it. Its coverage is the share of U it reaches, 1 when no
other arm found anything stronger than or incomparable with its best.
Nothing here assumes that φ implies a repair.

Reads DIR/instances.tsv and DIR/RUNS/*.json for the arms named, decides
implication as bench/graded_stats.py does (LTL through `ltlfilt`, LTLf
through `ltlf2dfa`), and reads and extends its cache, OUT/implications.json.
Every pair asked lies within one instance's union, so for two arms that
bench/graded_stats.py has already compared, a copy of its stats
directory's cache answers all of them. Only the pairs among this run's
formulas are loaded from it. OUT/implications.json is then rewritten with
those and any new ones; a link there is replaced, not written through.

Writes OUT/coverage-instances.csv (one row per instance and arm: |U|, the
arm's maximal set size, how many members of U it reaches and the share)
and prints, per arm, the mean and median coverage and the instances it
covers fully, then each pair of arms paired by instance with
bench/graded_stats.py's `describe`. Instances where no arm found a repair
are left out and counted; an arm without a repair there scores 0.

usage: coverage_stats.py DIR OUT [--runs runs-30] [--arms tuned,mutation-tuned]
       [--filter REGEX] [--jobs J]
"""
import argparse
import concurrent.futures as cf
import csv
import itertools
import re
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import graded_stats as G  # noqa: E402


def coverage(pools, finite):
    """(|U|, {arm: (maximal size, members of U reached)}) for one instance;
    pools maps each arm to its pooled repairs."""
    union = sorted(set().union(*pools.values()))
    pairs = [(x, y) for x in union for y in union if x != y]
    imp = dict(zip(pairs, G.implications(pairs, finite)))
    top = G.maximal(union, imp)
    out = {}
    for arm, pool in pools.items():
        mine = G.maximal(sorted(set(pool)), imp)
        reached = sum(any(r == u or imp[(r, u)] for r in mine) for u in top)
        out[arm] = (len(mine), reached)
    return len(top), out


def main(argv):
    p = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    p.add_argument('dir', type=Path)
    p.add_argument('out', type=Path)
    p.add_argument('--runs', default='runs-30')
    p.add_argument('--arms', default='tuned,mutation-tuned', help='comma-separated, two or more')
    p.add_argument('--filter', default='', help='only instances whose name this regex matches')
    p.add_argument('--jobs', type=int, default=1, help='instances compared at once')
    args = p.parse_args(argv)
    arms = args.arms.split(',')
    rows = [r for r in csv.DictReader(open(args.dir / 'instances.tsv'), delimiter='\t')
            if re.search(args.filter, r['name'])]
    family = {r['name']: r['family'] for r in rows}
    finite = {r['name'] for r in rows if r.get('semantics') == 'finite'}
    by = G.read_runs(args.dir / args.runs, family)
    names = [n for n in family if all((n, a) in by for a in arms)]
    pools = {}
    for n in names:
        seeds = set.intersection(*(set(by[(n, a)]) for a in arms))
        pools[n] = {a: [x['formula'] for s in sorted(seeds) for x in by[(n, a)][s]] for a in arms}
    args.out.mkdir(parents=True, exist_ok=True)
    cache = args.out / 'implications.json'
    wanted = {f for n in names for pool in pools[n].values() for f in pool}
    G.load_cache(cache, want=lambda fin, x, y: x in wanted and y in wanted)

    def measure(n):
        got = coverage(pools[n], n in finite)
        G.save_cache(cache, every=1800)
        return got

    with cf.ThreadPoolExecutor(args.jobs) as pool:
        results = dict(zip(names, pool.map(measure, names)))
    G.save_cache(cache)

    out_rows = []
    for n in names:
        size, per = results[n]
        for a in arms:
            maxi, reached = per[a]
            out_rows.append({'instance': n, 'family': family[n], 'arm': a, 'union_maximal': size,
                             'maximal': maxi, 'reached': reached,
                             'coverage': reached / size if size else None})
    with open(args.out / 'coverage-instances.csv', 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(out_rows[0]))
        w.writeheader()
        w.writerows(out_rows)

    entered = [n for n in names if results[n][0]]
    cov = {(r['instance'], r['arm']): r['coverage'] for r in out_rows}
    print(f'{len(entered)} of {len(names)} instances have a repair in some arm; '
          f'{len(G.UNDECIDED)} implication pairs undecided, read as not implied')
    sizes = [results[n][0] for n in entered]
    if sizes:
        print(f'union maximal set: median {statistics.median(sizes)}, mean '
              f'{statistics.mean(sizes):.2f}, max {max(sizes)}')
    for a in arms:
        c = [cov[(n, a)] for n in entered]
        print(f'{a}: coverage mean {statistics.mean(c):.3f}, median {statistics.median(c):.3f}, '
              f'full on {sum(x == 1 for x in c)}, none on {sum(x == 0 for x in c)} of {len(c)}')
    for a, b in itertools.combinations(arms, 2):
        d = [cov[(n, a)] - cov[(n, b)] for n in entered]
        print(f'{a} against {b} ({a} minus {b}): {G.describe(d)}')
    if G.HL_MISMATCH[0]:
        print(f'\n{G.HL_MISMATCH[0]} Hodges-Lehmann intervals disagree with the exact p at 0.05')


if __name__ == '__main__':
    main(sys.argv[1:])
