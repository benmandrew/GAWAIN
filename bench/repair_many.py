#!/usr/bin/env python3
"""Plants one to four faults in each trace set's formula, to see how recovery
falls with their number.

    repair_many.py [--faults TSV] [--split NAME] [--most K] [--seed S] > TABLE
    repair_many.py --scores SCORES.jsonl --table TABLE > SUMMARY.csv

Takes every trace set of the split once, with the formula psi that holds on
it. Each fault is a random one of a random class of `SINGLE`, planted in what
the one before it left. A draft is kept when it fails on the set and does not
mean what psi does. TABLE has the columns of `repair_faults.py`, and `fault`
is the number planted. Needs Spot on PATH (`nix develop`).

The second form reads the scores of repair_score.py for the rows of `exact`
on TABLE, and prints one row per number of faults: the instances, those where
psi neither implies phi nor follows from it (`apart`, contradicting ones
included), those whose psi costs 1, 2, or more edits as written, the shares
where psi is in the first tier (`first`), in any tier listed (`any`), or
where a repair of the first tier implies psi (`atleast`), and the median
least cost.
"""
import argparse
import concurrent.futures
import csv
import random
import sys
from pathlib import Path

import json
import statistics

from ltl_tree import holds, read_trace_set
from repair_stats import away
from repair_faults import HEAD, SINGLE, drafts, read, relation, show

HERE = Path(__file__).resolve().parent


def plant(job):
    """The row of `source` with `k` faults planted, or None after 200 tries."""
    source, k, seed = job
    rng = random.Random(f'{seed} {source["model"]} {k}')
    psi = read(source['psi'])
    _, atoms, _, runs, _ = read_trace_set(HERE / 'data/repair' / source['model'])
    finite = source['semantics'] == 'finite'
    for _ in range(200):
        phi = psi
        for _ in range(k):
            options = drafts(rng.choice(SINGLE), phi, atoms, rng)
            phi = rng.choice(options) if options else None
            if phi is None:
                break
        if phi is None or phi == psi:
            continue
        bad = sum(not holds(phi, w, atoms, finite) for w in runs)
        how = relation(source['semantics'], psi, phi) if bad else 'same'
        if how != 'same':
            return source | {'name': f"{source['name'].rsplit('~', 1)[0]}~{k}", 'phi': show(phi),
                             'fault': k, 'relation': how or 'unknown',
                             'fails': f'{bad / len(runs):.3f}'}
    return None


def summary(scores, table):
    """One row per number of faults, from the scores of `exact`'s rows."""
    faults = {f['name']: f for f in csv.DictReader(open(table), delimiter='\t')}
    by = {}
    for line in open(scores):
        s = json.loads(line)
        by.setdefault(int(faults[s['name']]['fault']), []).append((s, faults[s['name']]))
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('faults instances apart away1 away2 more first any atleast cost'.split())
    for k, rows in sorted(by.items()):
        n = len(rows)
        costs = [away(f) for _, f in rows]
        share = lambda xs: f'{sum(xs) / n:.3f}'
        found = [s for s, _ in rows if s['first'] is not None]
        out.writerow([k, n, share(f['relation'] in ('incomparable', 'disjoint') for _, f in rows),
                      costs.count('1'), costs.count('2'), costs.count('more'),
                      share(bool(s['same'][s['first']]) for s in found),
                      share(any(s['same']) for s in found),
                      share(bool(s['atleast'][s['first']]) for s in found),
                      statistics.median(s['first'] for s in found)])


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--faults', default=HERE / 'results/repair-faults.tsv')
    p.add_argument('--split', default='test')
    p.add_argument('--most', type=int, default=4)
    p.add_argument('--seed', type=int, default=1)
    p.add_argument('--scores')
    p.add_argument('--table')
    a = p.parse_args()
    if a.scores:
        return summary(a.scores, a.table)
    sources = {f['model']: f for f in csv.DictReader(open(a.faults), delimiter='\t')
               if f['split'] == a.split and f['backend'] == 'traces'}
    jobs = [(f, k, a.seed) for k in range(1, a.most + 1) for f in sources.values()]
    out = csv.DictWriter(sys.stdout, HEAD, delimiter='\t', lineterminator='\n')
    out.writeheader()
    with concurrent.futures.ProcessPoolExecutor(6) as pool:
        out.writerows(filter(None, pool.map(plant, jobs)))


if __name__ == '__main__':
    main()
