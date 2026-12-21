#!/usr/bin/env python3
"""Runs the genetic search or random mutation on the planted faults.

    repair_search.py FAULTS.tsv --out FILE --arm ga|mutation[,...] [--seeds 1-30]
        [--jobs N] [--binary PATH] [--limit SECS] [--flags '...'] [--suffix S]

Each run is one `search_bench` over the instance's vocabulary, with the
budget of docs/dev/evaluation.md: 30 generations of 40 on models and of 30 on
trace sets. One JSON line per run goes to FILE in the form that `exact`
prints, with the repairs as one tier in the search's own order, most similar
to phi first, and what stopped the search: `generations` when it used the
whole budget, `deadline` when --flags cut it short. A run already in FILE is
skipped, so the script resumes. A run with no result after --limit seconds is
written with no tiers.

--suffix goes after the arm's name in the rows, to tell budgets apart.

Run it in a memory-capped systemd scope inside `nix develop`.
"""
import argparse
import concurrent.futures
import csv
import json
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
# `--status binary` and the rates are the defaults of search_bench.
ARMS = {'ga': [], 'mutation': ['--search', 'random'], 'ga-tuned': ['--monotone-share', '0.75'],
        'ga-archive': ['--archive', 'on']}


def run(fault, arm, seed, a):
    size = '30' if fault['backend'] == 'traces' else '40'
    cmd = ['timeout', '-k', '5', str(a.limit), a.binary, '--backend', fault['backend'],
           '--model', str(HERE / 'data/repair' / fault['model']), '--ltl', fault['phi'],
           '--atoms', fault['atoms'], '--vocabulary', fault['atoms'], '--seed', str(seed),
           '--generations', '30', '--population', size, '--status', 'binary', *ARMS[arm],
           *a.flags.split()]
    if fault['property']:
        cmd += ['--property', fault['property']]
    start = time.time()
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    row = {'name': fault['name'], 'method': arm + a.suffix, 'seed': seed,
           'atoms': fault['atoms'].split(','), 'wall': round(time.time() - start, 3)}
    line = r.stdout.strip()
    found = json.loads(line) if line.startswith('{') else {}
    if found.get('repairs') is None:
        return {**row, 'status': 'failed', 'error': r.stderr.strip()[-200:]}
    members = [{'formula': m['formula']} for m in found['repairs'] if not m.get('initial_trivial')]
    row['stopped'] = found['stopped_by']
    return {**row, 'status': 'ok', 'cost': 0 if members else None, 'tiers': [{'members': members}]}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('faults')
    p.add_argument('--out', required=True)
    p.add_argument('--arm', default='ga,mutation')
    p.add_argument('--seeds', default='1-30')
    p.add_argument('--jobs', type=int, default=5)
    p.add_argument('--binary', default='target/release/search_bench')
    p.add_argument('--limit', type=int, default=300)
    p.add_argument('--flags', default='')
    p.add_argument('--suffix', default='')
    a = p.parse_args()
    lo, hi = map(int, a.seeds.split('-'))
    done = set()
    if Path(a.out).exists():
        done = {(r['name'], r['method'], r['seed']) for r in map(json.loads, open(a.out))}
    faults = list(csv.DictReader(open(a.faults), delimiter='\t'))
    jobs = [(f, arm, seed) for seed in range(lo, hi + 1) for f in faults for arm in a.arm.split(',')
            if (f['name'], arm + a.suffix, seed) not in done]
    print(f'{len(done)} runs done, {len(jobs)} to go', flush=True)
    with open(a.out, 'a') as out, concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        runs = [pool.submit(run, *j, a) for j in jobs]
        for i, r in enumerate(concurrent.futures.as_completed(runs), 1):
            print(json.dumps(r.result()), file=out, flush=True)
            if i % 500 == 0:
                print(f'{i} of {len(jobs)}', flush=True)


if __name__ == '__main__':
    main()
