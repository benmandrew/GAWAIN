#!/usr/bin/env python3
"""Checks rows of `exact` on trace sets against a second implementation.

    repair_check.py [--faults TSV] [--rows JSONL] [--sample N] [--trees MAX] [--seed S]

For each row of the sample, this script lists by itself every formula up to
the cost that `exact` reports, and evaluates each on every positive trace. It
then requires that

- each cheaper formula fails on a positive trace or is trivial;
- each member holds, is not trivial, and has the reported cost;
- no member implies another;
- some member implies every other repair of that cost.

Spot decides triviality and implication. Nothing is shared with the Rust
solver. A row whose balls hold more than `--trees` formulas is not drawn.
Exits 1 on the first disagreement. Needs Spot on PATH (`nix develop`).
"""
import argparse
import concurrent.futures
import csv
import json
import random
import sys
from collections import defaultdict
from pathlib import Path

from ltl_tree import read_trace_set
from repair_faults import flat, no, read, show, spot
from repair_words import prints, sample, values

HERE = Path(__file__).resolve().parent
TWO = ('&', '|', '->', '<->', 'U', 'W', 'R')


def order(t):
    """`t` with the operands of &, |, and <-> in one order."""
    if len(t) == 1 or t[0] == 'ap':
        return t
    kids = [order(c) for c in t[1:]]
    return (t[0], *(sorted(kids, key=repr) if t[0] in ('&', '|', '<->') else kids))


def place(t, path, new):
    """`t`, in the form of `order` and without double negations, with `new`
    at `path`, in that form too."""
    if not path:
        return new
    kids = list(t[1:])
    kids[path[0] - 1] = place(kids[path[0] - 1], path[1:], new)
    if t[0] == '!':
        return no(kids[0])
    return (t[0], *(sorted(kids, key=repr) if t[0] in ('&', '|', '<->') else kids))


def subtrees(t, path=()):
    yield path, t
    if t[0] != 'ap':
        for i, c in enumerate(t[1:], 1):
            yield from subtrees(c, (*path, i))


def moves(tree, atoms, grow=True):
    """The results of one move, as (cost, tree). Without `grow`, those that
    add an operand are left out."""
    for path, t in subtrees(tree):
        new = [(1, no(t))]
        new += [(1, (op, t)) for op in 'XFG']
        for a in atoms if grow else ():
            for op in TWO:
                new += [(2, (op, t, ('ap', a))), (2, (op, ('ap', a), t))]
        if t[0] == 'ap':
            new += [(1, ('ap', a)) for a in atoms if a != t[1]]
        elif t[0] in ('X', 'F', 'G'):
            new += [(1, t[1])] + [(1, (op, t[1])) for op in 'XFG' if op != t[0]]
        elif t[0] in TWO:
            _, l, r = t
            swaps = [(l, r), (r, l)] if t[0] in ('&', '|', '<->') else [(l, r)]
            new += [(1, (op, *s)) for op in TWO if op != t[0] for s in swaps]
            new += [(2, k) for k, gone in ((l, r), (r, l)) if len(gone) == 1 or gone[0] == 'ap']
        for cost, n in new:
            yield cost, place(tree, path, order(flat(n)))


def levels(phi, atoms, last, most):
    """The formulas first reached at each cost up to `last`, or None when
    there are more than `most`."""
    out = [{phi}]
    seen = {phi}
    for cost in range(1, last + 1):
        level = set()
        for by in (1, 2):
            for t in out[cost - by] if cost >= by else ():
                level |= {n for c, n in moves(t, atoms) if c == by and n not in seen}
                if len(seen) + len(level) > most:
                    return None
        seen |= level
        out.append(level)
    return out


def positives(path):
    """The positive traces of a set as batches of one shape each, and the
    letters that start them."""
    _, atoms, _, traces, _ = read_trace_set(path)
    groups = defaultdict(list)
    first = set()
    for letters, start in traces:
        groups[len(letters), start].append(letters)
        first.add(letters[0])
    out = []
    for (n, start), words in sorted(groups.items(), key=lambda g: g[0][0]):
        at = {a: [sum(int(w[p][k]) << i for i, w in enumerate(words)) for p in range(n)]
              for k, a in enumerate(atoms)}
        out.append(((start, at, n), (1 << len(words)) - 1))
    return atoms, out, first


def check(fault, row, most):
    """None when the balls are too large, else a list of disagreements."""
    atoms, batches, first = positives(HERE / 'data' / 'repair' / fault['model'])
    names = row['atoms']
    sem = fault['semantics']
    phi = order(read(fault['phi']))
    level = levels(phi, names, row['cost'], most)
    if level is None:
        return None
    fits = lambda t: all(values(t, b, full)[0] == full for b, full in batches)
    init = ' | '.join('(' + ' & '.join(('' if v == '1' else '!') + show(('ap', a)) for a, v in
                                       zip(atoms, letter)) + ')' for letter in sorted(first))
    words = sample(names, sem)

    def ask(formulas):
        out = []
        for i in range(0, len(formulas), 50):
            r = spot(sem, formulas[i:i + 50])
            if r is None:
                raise TimeoutError
            out += r
        return out
    bad = []
    for cost, trees in enumerate(level[:-1]):
        held = [show(t) for t in trees if fits(t)]
        for t, yes in zip(held, ask([f'({init}) & !({t})' for t in held])):
            if yes:
                bad.append(f'{t} costs {cost} and is a repair')
    members = [order(read(m['formula'])) for m in row['tiers'][row['cost']]['members']]
    texts = [show(m) for m in members]
    bad += [f'{show(m)} does not hold' for m in members if not fits(m)]
    bad += [f'{show(m)} does not cost {row["cost"]}' for m in members if m not in level[-1]]
    bad += [f'{t} is trivial' for t, yes in zip(texts, ask([f'({init}) & !({t})' for t in texts]))
            if not yes]
    pairs = [(a, b) for a in texts for b in texts if a != b]
    bad += [f'{a} implies {b}' for (a, b), yes in
            zip(pairs, ask([f'({a}) & !({b})' for a, b in pairs])) if not yes]
    marks = [prints(m, words) for m in members]
    # Per repair, the members that the words allow to imply it, in turn.
    open_ = [(t, [k for k, m in enumerate(marks) if not m & ~p])
             for t in level[-1] - set(members) if fits(t) for p in [prints(t, words)]]
    while open_:
        tried = [(t, ks) for t, ks in open_ if ks]
        left = [t for t, ks in open_ if not ks]
        for t, yes in zip(left, ask([f'({init}) & !({show(t)})' for t in left])):
            if yes:
                bad.append(f'no member implies {show(t)}')
        found = ask([f'({texts[ks[0]]}) & !({show(t)})' for t, ks in tried])
        open_ = [(t, ks[1:]) for (t, ks), yes in zip(tried, found) if yes]
    return bad


def one(job):
    fault, row, most = job
    try:
        return row['name'], check(fault, row, most)
    except TimeoutError:
        return row['name'], None


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--faults', default=HERE / 'results/repair-faults.tsv')
    p.add_argument('--rows', default=HERE / 'results/repair-traces.jsonl')
    p.add_argument('--sample', type=int, default=40)
    p.add_argument('--trees', type=int, default=3000)
    p.add_argument('--seed', type=int, default=1)
    a = p.parse_args()
    faults = {f['name']: f for f in csv.DictReader(open(a.faults), delimiter='\t')}
    rows = [json.loads(line) for line in open(a.rows)]
    rows = [r for r in rows if r.get('status') == 'exact'
            and sum(t['trees'] for t in r['tiers'][:r['cost'] + 1]) <= a.trees]
    random.Random(a.seed).shuffle(rows)
    done = wrong = 0
    with concurrent.futures.ProcessPoolExecutor(6) as pool:
        # A few more than the sample, for those that Spot gives up on.
        jobs = [(faults[r['name']], r, a.trees) for r in rows[:a.sample + a.sample // 4]]
        for name, bad in pool.map(one, jobs):
            if bad is None:
                print(f'{name}: not checked')
                continue
            done += 1
            wrong += bool(bad)
            for line in bad[:5]:
                print(f'{name}: {line}')
    print(f'{done} rows checked, {wrong} wrong')
    sys.exit(wrong > 0 or done < min(a.sample, len(rows)))


if __name__ == '__main__':
    main()
