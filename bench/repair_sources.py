#!/usr/bin/env python3
"""Lists formulas that hold on a model or a trace set, for repair_faults.py.

    repair_sources.py traces OUT              writes OUT/src-traces-{dev,test}.tsv
    repair_sources.py models > CANDIDATES     properties with phi = the property
    repair_sources.py held CANDIDATES ROWS OUT  writes OUT/src-models-{dev,test}.tsv

A trace set comes with the formula that separates it. The candidates on
models are every property of the RERS parallel problems that the explicit
back end can hold, and every property of the local MCC nets that the contest
calls true. ROWS are the output of `exact --cost 0` on them, which finds a
repair of cost 0 exactly when the property holds and is not trivial. A RERS
model has up to 69 atoms, and the encoding invariant over them all is too
large for the genetic search, so each source gets the atoms of its property
and others drawn at random, VOCABULARY in all. The dev and test splits share
no trace set and no model, and no MCC net at two sizes.
"""
import csv
import json
import os
import random
import re
import sys
from collections import defaultdict
from pathlib import Path

DATA = Path(__file__).resolve().parent / 'data'
HEAD = 'name family backend model atoms psi property semantics'.split()
VOCABULARY = 8  # atoms per instance on a model, psi's among them
PER_FAMILY = 10  # dev sets per family of trace sets; the test split has up to three times as many


def write(path, rows):
    with open(path, 'w') as f:
        print(*HEAD, sep='\t', file=f)
        for r in rows:
            print(*(r[k] for k in HEAD), sep='\t', file=f)


def traces(out):
    rng = random.Random(2026)
    families = defaultdict(list)
    for s in ('ltlf-learning', 'flie', 'scarlet'):
        for p in (DATA / s / 'sets').rglob('*.trace'):
            families[f'{s}/{p.relative_to(DATA / s / "sets").parts[0]}'].append(p)
    splits = {'dev': [], 'test': []}
    for family in sorted(families):
        paths = sorted(families[family])
        rng.shuffle(paths)
        cut = min(PER_FAMILY, len(paths) // 3)
        for split, some in (('dev', paths[:cut]), ('test', paths[cut:cut + 3 * PER_FAMILY])):
            for p in some:
                with open(p) as f:
                    head = dict(line.rstrip('\n').split(' ', 1) for _, line in zip(range(3), f))
                if 'formula' in head:
                    rel = p.relative_to(DATA)
                    name = f'{rel.parts[0]}_{"_".join(rel.parts[2:])}'[:-len('.trace')]
                    splits[split].append(dict(zip(HEAD, (
                        name, family, 'traces', f'../{rel}', ','.join(head['atoms'].split()),
                        head['formula'], '', head['semantics']))))
    for split, rows in splits.items():
        write(f'{out}/src-traces-{split}.tsv', rows)


def models():
    print(*(h if h != 'psi' else 'phi' for h in HEAD), sep='\t')
    for year, last in ((2016, 106), (2017, 102), (2018, 101), (2019, 102)):
        for problem in range(101, last + 1):
            path = next((DATA / f'rers/{year}').rglob(f'problem{problem}*.pml'))
            text = path.read_text()
            atoms = re.findall(r'^#define\s+(p_\w+)\s', text, re.M)
            for m in re.finditer(r'^ltl p(\d+)\s*\{(.*)\}\s*$', text, re.M):
                print(f'rers{year}-{problem}-p{m[1]}', f'rers{year}-{problem}', 'explicit',
                      f'../{path.relative_to(DATA)}', ','.join(atoms), ' '.join(m[2].split()), '',
                      'infinite', sep='\t')
    for net in sorted(os.listdir(DATA / 'mcc/inputs')):
        for kind in 'CF':
            path = DATA / f'mcc/oracle/{net}-LTL{kind}.out'
            for line in open(path) if path.exists() else ():
                words = line.split()
                if words[:1] == ['FORMULA'] and words[2] == 'TRUE':
                    print(f'mcc-{words[1]}', f'mcc-{net}', 'tapaal', f'../mcc/inputs/{net}', '', '',
                          words[1], 'infinite', sep='\t')


def net(family):
    """The family without the size of an MCC net."""
    return re.sub(r'-(PT|COL)-.*', '', family)


def held(candidates, rows, out):
    found = {r['name']: r for r in map(json.loads, open(rows)) if r.get('cost') == 0}
    rng = random.Random(2026)
    sources = [r for r in csv.DictReader(open(candidates), delimiter='\t') if r['name'] in found]
    for r in sources:
        r['psi'] = r['phi'] or found[r['name']]['phi']
        used = {a for a in found[r['name']]['atoms'] if re.search(rf'\b{a}\b', r['psi'])}
        others = sorted(set(r['atoms'].split(',')) - used - {''})
        more = rng.sample(others, min(len(others), max(0, VOCABULARY - len(used))))
        r['atoms'] = ','.join(sorted(used | set(more)))
    dev = set()
    for kind in ('rers', 'mcc'):
        names = sorted({r['family'] for r in sources if r['family'].startswith(kind)})
        rng.shuffle(names)
        dev |= set(names[:len(names) // 3])
    write(f'{out}/src-models-dev.tsv', [r for r in sources if r['family'] in dev])
    nets = {net(f) for f in dev}
    write(f'{out}/src-models-test.tsv', [r for r in sources if net(r['family']) not in nets])


if __name__ == '__main__':
    {'traces': traces, 'models': models, 'held': held}[sys.argv[1]](*sys.argv[2:])
