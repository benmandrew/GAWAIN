#!/usr/bin/env python3
"""Summarises how often each method gets the planted formula back.

    repair_stats.py --runs SCORES.jsonl... > bench/results/repair-runs.csv
    repair_stats.py [--out bench/results/repair-summary.csv] [--split test]

`--runs` adds up the scores of repair_score.py for repeated searches, one row
per instance and method. The second form reads the committed results and
writes one row per method, kind of model, and group: all faults, each fault
class, each relation of psi to phi, and each edit cost of psi as written (1,
2, or more). The gate of the genetic search and of random mutation drops a
repair that contradicts phi, so `joint` leaves out the faults whose psi does.
The rates are shares of instances, with a search's runs averaged within each
instance first:

- `top1`, `top3`: psi, or an equivalent, is the first or among the first
  three repairs listed;
- `listed`: psi is among the repairs listed; for `exact`, those of the least
  cost, strongest first;
- `next`: the same with the next cost that has a repair (`exact` only);
- `atleast`: some listed repair implies psi;
- `closest`: some listed repair is equivalent to one of those that `exact`
  lists, which for `exact` says that it found a repair;
- `ever`: some run lists psi, of 30 seeds (10 for `ga-tuned`, and 5 for a
  method that ends in `-60s`).

`low` and `high` bound `listed` by a 95% bootstrap over instances. `members`
and `wall` are medians. A run without a result counts as a miss.
"""
import argparse
import csv
import json
import random
import statistics
import sys
from collections import defaultdict
from pathlib import Path

from repair_check import moves, order
from repair_faults import read

RESULTS = Path(__file__).resolve().parent / 'results'
RUN = 'name method runs failed top1 top3 listed atleast closest members wall'.split()
RATES = ('top1', 'top3', 'listed', 'atleast', 'closest')
METHODS = ('exact', 'ga', 'ga-tuned', 'mutation', 'ga-60s', 'ga-tuned-60s', 'mutation-60s')
OUT = ('method kind group value instances top1 top3 listed low high next atleast closest ever '
       'members wall').split()


def measures(s):
    """One scored row as the measures of one run."""
    first = s['first']
    same = s['same'][first] if first is not None else []
    later = [x for x in s['same'][first + 1:]] if first is not None else []
    return {'top1': 0 in same, 'top3': any(i < 3 for i in same), 'listed': bool(same),
            'next': bool(same) or any(later),
            'atleast': first is not None and bool(s['atleast'][first]),
            'closest': first is not None and bool(s['closest'][first]),
            'members': s['members'][first] if first is not None else 0, 'wall': s['wall']}


def runs(paths):
    groups = defaultdict(list)
    for path in paths:
        for line in open(path):
            s = json.loads(line)
            groups[s['name'], s['method']].append(s)
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(RUN)
    for (name, method), rows in sorted(groups.items()):
        m = [measures(s) for s in rows]
        walls = [s['wall'] for s in rows]
        out.writerow([name, method, len(rows), sum(s['status'] != 'ok' for s in rows),
                      *(sum(x[k] for x in m) for k in RATES),
                      statistics.median(x['members'] for x in m),
                      round(statistics.median(walls), 3)])


def interval(values):
    rng = random.Random(1)
    means = sorted(statistics.fmean(rng.choices(values, k=len(values))) for _ in range(2000))
    return means[49], means[1949]


def away(fault):
    """The edit cost of psi from phi: '1', '2', or 'more'."""
    atoms = fault['atoms'].split(',')
    phi, psi = (order(read(fault[k])) for k in ('phi', 'psi'))
    there, back = set(moves(phi, atoms, False)), set(moves(psi, atoms, False))
    if (1, psi) in there:
        return '1'
    # A move of cost 1 can be undone for 1, and one that adds an operand is
    # undone by taking it away.
    if (2, psi) in there or (2, phi) in back or any(c == 1 and (1, t) in back for c, t in there):
        return '2'
    return 'more'


def summary(split, out):
    with open(RESULTS / 'repair-faults.tsv') as f:
        faults = {r['name']: r for r in csv.DictReader(f, delimiter='\t') if r['split'] == split}
    rows = defaultdict(dict)  # method -> name -> measures
    for line in open(RESULTS / 'repair-scores.jsonl'):
        s = json.loads(line)
        if s['name'] in faults:
            rows['exact'][s['name']] = measures(s) | {'ever': ''}
    with open(RESULTS / 'repair-runs.csv') as f:
        for r in csv.DictReader(f):
            if r['name'] in faults:
                n = int(r['runs'])
                rates = {k: int(r[k]) / n for k in RATES}
                rows[r['method']][r['name']] = rates | {
                    'next': '', 'ever': rates['listed'] > 0, 'members': float(r['members']),
                    'wall': float(r['wall'])}
    groups = {'fault': lambda f: f['fault'], 'relation': lambda f: f['relation'],
              'away': lambda f: f['away']}
    for f in faults.values():
        f['away'] = away(f)
    w = csv.writer(out, lineterminator='\n')
    w.writerow(OUT)
    for kind in ('traces', 'models'):
        mine = [n for n, f in faults.items() if (f['backend'] == 'traces') == (kind == 'traces')]
        cells = [('all', 'all', mine),
                 ('all', 'joint', [n for n in mine if faults[n]['relation'] != 'disjoint'])]
        for g, key in groups.items():
            for value in dict.fromkeys(key(faults[n]) for n in mine):
                cells.append((g, value, [n for n in mine if key(faults[n]) == value]))
        for group, value, names in cells:
            for method in METHODS:
                got = [rows[method][n] for n in names if n in rows[method]]
                if not got:
                    continue
                rate = {k: '' if got[0][k] == '' else f'{statistics.fmean(x[k] for x in got):.3f}'
                        for k in ('top1', 'top3', 'listed', 'next', 'atleast', 'closest', 'ever')}
                low, high = interval([float(x['listed']) for x in got])
                walls = [x['wall'] for x in got if x['wall'] is not None]
                w.writerow([method, kind, group, value, len(got), rate['top1'], rate['top3'],
                            rate['listed'], f'{low:.3f}', f'{high:.3f}', rate['next'],
                            rate['atleast'], rate['closest'], rate['ever'],
                            f"{statistics.median(x['members'] for x in got):g}",
                            f'{statistics.median(walls):.3f}' if walls else ''])


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--runs', nargs='+')
    p.add_argument('--out', default=RESULTS / 'repair-summary.csv')
    p.add_argument('--split', default='test')
    a = p.parse_args()
    if a.runs:
        runs(a.runs)
    else:
        with open(a.out, 'w') as f:
            summary(a.split, f)


if __name__ == '__main__':
    main()
