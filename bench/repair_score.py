#!/usr/bin/env python3
"""Scores repairs against the planted faults.

    repair_score.py FAULTS.tsv ROWS.jsonl... [--exact ROWS.jsonl]
        [--jobs N] > SCORES.jsonl

ROWS are the output of `exact` or of repair_search.py. Each repair is
compared with psi, the formula before the fault: random words, and traces
with some values changed, refute most implications, and Spot decides the
rest. On a RERS model at most one atom
holds at a time, and formulas are compared on such words only. Printed per
row, with a list entry per edit cost (one in all for a search):

- `first`: the least cost with a repair, null when there is none;
- `trivial`: the trivial repairs listed, which are then left out;
- `members`: the number of repairs;
- `same`: the places (from 0) of those equivalent to psi;
- `atleast`: the places of those that imply psi;
- `closest`: with `--exact`, the places of those equivalent to one of the
  strongest repairs of the least cost in its rows;
- `unknown`: the questions that Spot gave up on, read as *no*.

Needs Spot's ltlfilt and ltlf2dfa on PATH (`nix develop`).
"""
import argparse
import concurrent.futures
import csv
import itertools
import json
import subprocess
from collections import defaultdict
from pathlib import Path

from ltl_tree import read_trace_set, subtrees
from repair_faults import read, show, spot
from repair_words import near, prints, sample

DATA = Path(__file__).resolve().parent / 'data/repair'


def finite(formula):
    """Whether some finite word satisfies `formula`, by its minimal automaton,
    or None after 6 s. Often fast where ltlfilt is not."""
    try:
        r = subprocess.run(['ltlf2dfa', '-f', formula], stdout=subprocess.PIPE,
                           stderr=subprocess.DEVNULL, text=True, timeout=6)
    except subprocess.TimeoutExpired:
        return None
    return None if r.returncode else '{0}' in r.stdout.split('--BODY--')[1]


def ask(semantics, queries):
    """Spot's answers to `queries`. A batch that fails is split, since one
    formula can stop it."""
    n = len(queries)
    if n <= 60:
        found = spot(semantics, queries, 6) if n else []
        if found is not None:
            return found
        if semantics == 'finite':
            return [finite(q) for q in queries]
        if n == 1:
            return [None]
    cut = n // 2 if n <= 60 else 60
    return ask(semantics, queries[:cut]) + ask(semantics, queries[cut:])


def compare(fault, atoms, formulas, least):
    """Per formula and each of psi and `least`, whether the first has a word
    that the second lacks, and the reverse; None where Spot gives up. A pair
    with one of `least` that random words tell apart is left out."""
    words, seen, rules = sample(atoms, fault['semantics']), {}, {}
    if fault['backend'] == 'traces':
        _, names, _, pos, neg = read_trace_set(DATA / fault['model'])
        words += [near(run, start, names) for run, start in (*pos[:20], *neg[:20])]

    def print_of(f):
        if f not in seen:
            seen[f] = prints(read(f), words)
        return seen[f]

    def rule(f, g):
        """That at most one of the atoms of `f` and `g` holds at a time, as
        text, and the words that keep to it. The other atoms can be false."""
        if fault['backend'] != 'explicit':
            return '', -1
        used = tuple(a for a in atoms if any(('ap', a) in trees[x] for x in (f, g)))
        if used not in rules:
            clash = ' | '.join(f'({a} & {b})' for a, b in itertools.combinations(used, 2))
            text = f'G(!({clash or 0}))'
            rules[used] = f' & {text}', prints(read(text), words)
        return rules[used]
    trees = {f: set(subtrees(read(f))) for f in {fault['psi'], *formulas, *least}}
    pairs = [(f, fault['psi']) for f in formulas]
    pairs += [(f, g) for f in formulas for g in ([f] if f in least else least)
              if not (print_of(f) ^ print_of(g)) & rule(f, g)[1]]
    found, asked = {}, {}
    for a, b in dict.fromkeys(q for f, g in pairs for q in ((f, g), (g, f))):
        always, kept = rule(a, b)
        if a == b:
            found[a, b] = False
        elif print_of(a) & ~print_of(b) & kept:
            found[a, b] = True
        else:
            asked[a, b] = f'({a}) & !({b}){always}'
    found |= zip(asked, ask(fault['semantics'], list(asked.values())))
    return {(f, g): (found[f, g], found[g, f]) for f, g in pairs}


def trivial(fault, formulas):
    """Those of `formulas` that the first letters of a trace set settle.
    `exact` lists none, and search_bench flags none past 16 letters."""
    if fault['backend'] != 'traces':
        return set()
    semantics, names, _, runs, _ = read_trace_set(DATA / fault['model'])
    words = [near(run, start, names, 1) for run, start in runs[:20]]
    full, out, asked = prints(('true',), words), set(), {}
    for f in formulas:
        tree = read(f)
        if prints(tree, words) == full:
            used = [(i, a) for i, a in enumerate(names) if ('ap', a) in subtrees(tree)]
            letters = {' & '.join(('' if run[0][i] == '1' else '!') + show(('ap', a))
                                  for i, a in used) or '1' for run, _ in runs}
            asked[f] = f"({' | '.join(f'({x})' for x in sorted(letters))}) & !({f})"
    for f, yes in zip(asked, ask(semantics, list(asked.values()))):
        if yes is False:
            out.add(f)
    return out


def score(fault, rows, least):
    """The scores of all rows of one instance; `least` are the strongest
    repairs of the least cost."""
    psi = fault['psi']
    tiers = [[[m['formula'] for m in t['members']] for t in r.get('tiers', [])] for r in rows]
    atoms = sorted({*fault['atoms'].split(','), *(a for r in rows for a in r.get('atoms', []))})
    formulas = list(dict.fromkeys(f for r in tiers for t in r for f in t))
    out_of = trivial(fault, formulas)
    dropped = [sum(f in out_of for t in r for f in t) for r in tiers]
    tiers = [[[f for f in t if f not in out_of] for t in r] for r in tiers]
    formulas = [f for f in formulas if f not in out_of]
    found = compare(fault, atoms, formulas, least)
    equal = (False, False)
    out = []
    for r, ts, gone in zip(rows, tiers, dropped):
        def places(test):
            return [[i for i, f in enumerate(t) if test(f)] for t in ts]
        s = {'name': r['name']}
        s |= {k: r[k] for k in ('method', 'seed') if k in r}
        first = r.get('cost')
        if 'method' in r and not any(ts):
            first = None
        s |= {'status': r['status'], 'first': first, 'trivial': gone,
              'members': [len(t) for t in ts],
              'same': places(lambda f: found[f, psi] == equal),
              'atleast': places(lambda f: found[f, psi][0] is False),
              'closest': places(lambda f: any(found.get((f, g)) == equal for g in least)),
              'unknown': sum(found[f, psi].count(None) for t in ts for f in t),
              # To the least cost with a repair, when that is known.
              'wall': r['tiers'][r['cost']].get('wall', r['wall']) if r.get('cost') is not None
              else r['wall']}
        out.append(s)
    return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('faults')
    p.add_argument('rows', nargs='+')
    p.add_argument('--exact')
    p.add_argument('--jobs', type=int, default=6)
    a = p.parse_args()
    faults = {f['name']: f for f in csv.DictReader(open(a.faults), delimiter='\t')}
    least, rows = defaultdict(list), defaultdict(list)
    for r in map(json.loads, open(a.exact) if a.exact else []):
        if r.get('cost') is not None:
            least[r['name']] = [m['formula'] for m in r['tiers'][r['cost']]['members']]
    for path in a.rows:
        for line in open(path):
            r = json.loads(line)
            if 'fail' in r:
                r = {'name': r['fail'], 'status': 'failed', 'wall': None}
            rows[r['name']].append(r)
    with concurrent.futures.ProcessPoolExecutor(a.jobs) as pool:
        jobs = [pool.submit(score, faults[n], rows[n], least[n]) for n in rows]
        for done in concurrent.futures.as_completed(jobs):
            for s in done.result():
                print(json.dumps(s), flush=True)


if __name__ == '__main__':
    main()
