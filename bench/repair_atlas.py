#!/usr/bin/env python3
"""Runs ATLAS (Zhang et al., ICSE 2025) on the trace-set faults, as a baseline.

    repair_atlas.py FAULTS.tsv --atlas DIR --out FILE [--jobs N]
        [--timeout SECS] [--slack N] [--names A,B] [--negatives] [--learn]

ATLAS learns an LTL formula from traces by MaxSAT over AlloyMax. Its repair
mode (Section VII-B of the paper) keeps as many edges of the old formula's
DAG as it can, then makes the formula as small as it can, within a bound on
the nodes. This script writes one task per instance in that form, with phi
as the old formula, the positive traces of the trace set, no negatives, so
ATLAS sees what the solver sees, and every operator ATLAS has. With
--negatives it also gets the set's negative traces, which psi labelled and
the solver never sees. --learn leaves phi out, and ATLAS then only learns
the smallest formula that separates the traces. The bound is
the nodes of phi's DAG plus --slack. ATLAS has no W, R, <->, constants or
finite words, so phi is rewritten without the first three by Spot, and rows
with a constant or under LTLf are written as `unsupported`.

One JSON line per instance goes to FILE in the form of repair_search.py,
with ATLAS's formula as the only member of one tier, so repair_score.py
scores it. A row already in FILE is skipped. DIR is an unpacked ATLAS
release, with bin/Atlas.jar and lib/open-wbo executable; it needs Java.

Run it in a memory-capped systemd scope inside `nix develop`, for ltlfilt.
"""
import argparse
import concurrent.futures
import csv
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

from ltl_tree import parse_all, read_trace_set, show

HERE = Path(__file__).resolve().parent
SIG = {'&': 'And', '|': 'Or', '->': 'Imply', 'U': 'Until', '!': 'Neg', 'X': 'X', 'F': 'F',
       'G': 'G'}
OPS = 'G,F,!,U,&,|,->,X'


def binary(tree):
    """tree with every n-ary & and | folded to the left."""
    if tree[0] == 'ap':
        return tree
    kids = [binary(c) for c in tree[1:]]
    while len(kids) > 2:
        kids = [(tree[0], kids[0], kids[1]), *kids[2:]]
    return (tree[0], *kids)


def unsupported(tree):
    if tree[0] == 'ap':
        return False
    return tree[0] not in SIG or any(unsupported(c) for c in tree[1:])


def dag(tree, literal):
    """The signatures and the edges of tree's DAG, shared subtrees once, and
    the number of its nodes."""
    names, sigs, edges, count = {}, [], [], {}

    def node(t):
        if t[0] == 'ap':
            names.setdefault(t, literal[t[1]])
            return names[t]
        if t not in names:
            kids = [node(c) for c in t[1:]]
            sig = SIG[t[0]]
            count[sig] = count.get(sig, -1) + 1
            names[t] = f'{sig}{count[sig]}'
            sigs.append((names[t], sig))
            edges.extend(f'{names[t]}->{k}' for k in kids)
        return names[t]

    node(tree)
    return [f'one sig {n} extends {s} {{}}' for n, s in sigs], \
        sorted(set(edges)), len(names)


def prefix(tree, literal):
    if tree[0] == 'ap':
        return literal[tree[1]]
    return f'{tree[0]}({",".join(prefix(c, literal) for c in tree[1:])})'


def lasso(states, k):
    return ';'.join(','.join(s) for s in states) + f'::{k}'


def back(text, atoms):
    """ATLAS's prefix formula in Spot's syntax, over the instance's atoms."""
    tokens = re.findall(r'->|[&|!UXFG(),]|x\d+', text)

    def term(i):
        t = tokens[i]
        if re.fullmatch(r'x\d+', t):
            return ('ap', atoms[int(t[1:])]), i + 1
        args, i = [], i + 2
        while True:
            a, i = term(i)
            args.append(a)
            if tokens[i] == ')':
                return (t, *args), i + 1
            i += 1

    tree, end = term(0)
    assert end == len(tokens), text
    return show(tree)


def run(fault, tree, a):
    row = {'name': fault['name'], 'method': 'atlas', 'atoms': fault['atoms'].split(',')}
    semantics, atoms, _, positives, negatives = read_trace_set(HERE / 'data/repair' / fault['model'])
    if tree is None or semantics != 'infinite' or unsupported(tree):
        return row | {'status': 'unsupported', 'wall': 0}
    literal = {x: f'x{i}' for i, x in enumerate(atoms)}
    sigs, edges, nodes = dag(tree, literal)
    task = '\n'.join([*(lasso(s, k) for s, k in positives), '---',
                      *(lasso(s, k) for s, k in (negatives if a.negatives else [])), '---', OPS, '---',
                      f'[{nodes + a.slack}]', '---', prefix(tree, literal), '---',
                      *([] if a.learn else sigs),
                      *([f'fact {{ maxsome[2] subDAG[root] & ({" + ".join(edges)}) }}']
                        if edges and not a.learn else []), ''])
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'task.trace'
        path.write_text(task)
        start = time.monotonic()
        try:
            out = subprocess.run(
                ['java', '-Xmx3g', f'-Djava.io.tmpdir={tmp}', f'-Djava.library.path={a.atlas}/lib',
                 '-cp', f'{a.atlas}/bin/Atlas.jar', 'cmu.s3d.ltl.app.CLIKt', '-f', str(path),
                 '-s', 'OpenWBOWeighted', '-T', str(a.timeout)],
                capture_output=True, text=True, timeout=a.timeout + 60, cwd=a.atlas).stdout
        except subprocess.TimeoutExpired:
            out = ''
        wall = time.monotonic() - start
    last = next(csv.reader([out.strip().splitlines()[-1]])) if out.strip() else []
    if len(last) < 9 or last[8] in ('', '-') or last[7].startswith('ERR'):
        return row | {'status': 'timeout' if not last or 'ERR' not in ''.join(last) else 'error',
                      'wall': wall, 'atlas': last[7:8]}
    try:
        formula = back(last[8], atoms)
    except (IndexError, KeyError, AssertionError):
        return row | {'status': 'unreadable', 'wall': wall, 'atlas': last[8:9]}
    return row | {'status': 'atlas', 'wall': wall, 'nodes': nodes + a.slack,
                  'tiers': [{'members': [{'formula': formula}]}]}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('faults')
    p.add_argument('--atlas', required=True, type=lambda s: str(Path(s).resolve()))
    p.add_argument('--out', required=True)
    p.add_argument('--jobs', type=int, default=5)
    p.add_argument('--timeout', type=int, default=60)
    p.add_argument('--slack', type=int, default=4)
    p.add_argument('--names')
    p.add_argument('--negatives', action='store_true')
    p.add_argument('--learn', action='store_true')
    a = p.parse_args()
    wanted = set(a.names.split(',')) if a.names else None
    done = {json.loads(l)['name'] for l in open(a.out)} if Path(a.out).exists() else set()
    faults = [f for f in csv.DictReader(open(a.faults), delimiter='\t')
              if f['backend'] == 'traces' and f['name'] not in done
              and (wanted is None or f['name'] in wanted)]
    rewritten = subprocess.run(['ltlfilt', '--unabbreviate=e^MRW'],
                               input=''.join(f['phi'] + '\n' for f in faults),
                               capture_output=True, text=True, check=True).stdout.splitlines()
    trees = [binary(t) for t in parse_all(rewritten)] if faults else []
    with open(a.out, 'a') as out, concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        for row in pool.map(lambda f, t: run(f, t, a), faults, trees):
            print(json.dumps(row), file=out, flush=True)


if __name__ == '__main__':
    main()
