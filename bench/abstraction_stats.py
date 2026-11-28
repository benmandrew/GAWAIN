#!/usr/bin/env python3
"""Paired wall-time comparison of a baseline arm and the abstraction arm.

usage: abstraction_stats.py RUNS_DIR [--base tuned] [--arm tuned-abstract] [--csv OUT]

Reads RUNS_DIR/<instance>-<arm>-<seed>.json. Pairs runs by (instance, seed).
Per instance: the median over seeds of the paired difference (arm - base)
and of the log ratio. Per group (small / large, by RERS problem): the median
of the instance medians with a bootstrap 95% CI, the Hodges-Lehmann shift,
the Wilcoxon signed-rank p over instances, and the signs. Also checks that
each pair followed the same trajectory (same back-end calls and repairs).
"""
import argparse
import collections
import csv
import json
import math
import re
from pathlib import Path

import numpy as np
from scipy import stats

SMALL = re.compile(r'rers2016-10[1-4]-')
RNG = np.random.default_rng(0)


def load(d, arm):
    out = {}
    pat = re.compile(rf'^(.*)-{re.escape(arm)}-(\d+)\.json$')
    for f in Path(d).glob('*.json'):
        m = pat.match(f.name)
        if not m:
            continue
        line = f.read_text().strip().splitlines()
        if not line:
            continue
        out[(m.group(1), int(m.group(2)))] = json.loads(line[-1])
    return out


def boot_median(x, n=10000):
    x = np.asarray(x)
    if len(x) == 0:
        return (math.nan, math.nan)
    b = np.median(RNG.choice(x, (n, len(x))), axis=1)
    return tuple(np.percentile(b, [2.5, 97.5]))


def hodges_lehmann(x):
    x = np.asarray(x)
    w = (x[:, None] + x[None, :]) / 2
    return float(np.median(w[np.triu_indices(len(x))]))


def summary(name, rows, key):
    x = [r[key] for r in rows]
    if not x:
        return
    lo, hi = boot_median(x)
    p = stats.wilcoxon(x).pvalue if any(v != 0 for v in x) else 1.0
    up = sum(v > 0 for v in x)
    down = sum(v < 0 for v in x)
    print(f'  {key:<22} median {np.median(x):+8.3f} [{lo:+.3f}, {hi:+.3f}]  '
          f'HL {hodges_lehmann(x):+8.3f}  p={p:.2g}  +{up}/-{down}/={len(x) - up - down}')


def main():
    a = argparse.ArgumentParser()
    a.add_argument('runs')
    a.add_argument('--base', default='tuned')
    a.add_argument('--arm', default='tuned-abstract')
    a.add_argument('--csv')
    a = a.parse_args()
    base, arm = load(a.runs, a.base), load(a.runs, a.arm)
    pairs = sorted(set(base) & set(arm))
    print(f'{len(base)} {a.base} runs, {len(arm)} {a.arm} runs, {len(pairs)} pairs')
    by_inst = collections.defaultdict(list)
    mismatched = []
    for k in pairs:
        b, r = base[k], arm[k]
        same = (b.get('backend_calls') == r.get('backend_calls')
                and b.get('repairs') == r.get('repairs'))
        if not same:
            mismatched.append(k)
        by_inst[k[0]].append(dict(
            seed=k[1],
            wall=r['wall'] - b['wall'],
            log_wall=math.log(r['wall'] / b['wall']),
            backend=r.get('backend_time', math.nan) - b.get('backend_time', math.nan),
            base_wall=b['wall'], base_backend=b.get('backend_time', math.nan),
            proofs=r.get('abstract_proofs', 0), calls=r.get('backend_calls', 0),
            refinements=r.get('refinements', 0),
            kept=r.get('kept_components', 0), comps=r.get('components', 0),
            abstract_time=r.get('abstract_time', 0.0)))
    print(f'{len(mismatched)} pairs with a different trajectory: {mismatched[:10]}')
    inst = []
    for name, rs in sorted(by_inst.items()):
        med = lambda k: float(np.median([r[k] for r in rs]))
        inst.append(dict(
            instance=name, group='small' if SMALL.match(name) else 'large', seeds=len(rs),
            base_wall=med('base_wall'), base_backend=med('base_backend'),
            wall=med('wall'), log_wall=med('log_wall'), backend=med('backend'),
            proof_share=float(np.median([r['proofs'] / r['calls'] if r['calls'] else 0 for r in rs])),
            refinements=med('refinements'), kept=med('kept'), comps=med('comps'),
            abstract_time=med('abstract_time')))
    if a.csv:
        with open(a.csv, 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=list(inst[0]))
            w.writeheader()
            w.writerows(inst)
    for group in ('small', 'large', None):
        rows = [r for r in inst if group is None or r['group'] == group]
        if not rows:
            continue
        print(f'\n{group or "all"}: {len(rows)} instances')
        for k in ('base_wall', 'base_backend', 'proof_share', 'refinements', 'abstract_time'):
            x = [r[k] for r in rows]
            print(f'  {k:<22} median {np.median(x):8.3f}  (min {min(x):.3f}, max {max(x):.3f})')
        for k in ('wall', 'backend', 'log_wall'):
            summary(group, rows, k)
        ratio = math.exp(hodges_lehmann([r['log_wall'] for r in rows]))
        print(f'  wall ratio (HL of log) {ratio:.3f}')


if __name__ == '__main__':
    main()
