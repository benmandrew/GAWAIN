#!/usr/bin/env python3
"""Plants faults in formulas that hold, to make repair instances with a known
answer ("Planted faults" in docs/dev/exact.md).

SOURCES is a tab-separated table with the columns name, family, backend,
model, atoms, psi and semantics, where psi holds on the model. For each
row that the script keeps, phi is psi after one fault. The classes come from the
mutation operators of Black, Okun and Yesha (2000) and the catalogue of
misconceptions of Greenman et al. (2022, 2024):

  atom     an atom for another              negate   one negation too many or few
  boolop   one of & | -> <-> for another    tempop   F for G, or U, W, R for another
  dropcond an operand of & | -> lost        addcond  an atom joined by & or |
  implicit an F or G lost                   extra    an F or G added
  index    an X lost or added
  regroup  (a . b) : c as a . (b : c)       scope    op(a . b) as op(a) . b or a . op(b)
  exclusive a U (!a & b) for a U b, or back swap     a -> b, a U b with sides swapped
  pair     two faults of the first nine classes

On a trace set, phi has to fail on some positive trace, and the script
decides that itself. On other models most faults leave a formula that still
holds, so `--drafts N` lists up to N per source and class, `exact --cost 0`
decides each (ROWS), and `--pick ROWS` keeps those that fail. `relation` is
how psi lies to phi: stronger, weaker, incomparable, or disjoint, by Spot. Drafts of one source and class differ by seed only.

usage: repair_faults.py SOURCES DIR --per-class N --seed S --split NAME [--drafts N] > TABLE
       repair_faults.py DRAFTS DIR --per-class N --pick ROWS > TABLE
"""
import argparse
import csv
import json
import random
import re
import subprocess
import sys
from collections import defaultdict

from ltl_tree import holds, read_trace_set

TOKEN = re.compile(r'\s*(X\[!\]|<->|->|<>|\[\]|&&?|\|\|?|!|\(|\)|"[^"]*"|[A-Za-z_]\w*|[01])')
WORDS = {'&&': '&', '||': '|', '<>': 'F', '[]': 'G', 'V': 'R', 'true': '1', 'false': '0'}
UNARY = ('!', 'X', 'F', 'G')
LOGIC = ('&', '|', '->', '<->')
TIME = ('U', 'W', 'R')
SINGLE = ('atom', 'negate', 'boolop', 'tempop', 'dropcond', 'addcond', 'implicit', 'extra', 'index')
CLASSES = (*SINGLE, 'regroup', 'scope', 'exclusive', 'swap', 'pair')


def read(text):
    """The tree of `text` as it is written, in binary operators."""
    tokens, at = [], 0
    text = text.strip()
    while at < len(text):
        m = TOKEN.match(text, at)
        if not m:
            raise ValueError(text[at:])
        word = m[1]
        prefix = re.match(r'[FGX]+(?=[a-z_]|$)', word)
        if prefix and word not in ('X[!]',):
            tokens += list(prefix[0])
            word = word[prefix.end():]
        if word:
            tokens.append(WORDS.get(word, word))
        at = m.end()

    def level(k, i):
        """Operators of level k and tighter, from token i."""
        if k == 4:
            return unit(i)
        ops = (('->', '<->'), ('|',), ('&',), TIME)[k]
        left, i = level(k + 1, i)
        while i < len(tokens) and tokens[i] in ops:
            op = tokens[i]
            right, i = level(k if k in (0, 3) else k + 1, i + 1)
            left = (op, left, right)
        return left, i

    def unit(i):
        t = tokens[i]
        if t == '(':
            tree, i = level(0, i + 1)
            if tokens[i] != ')':
                raise ValueError('parenthesis')
            return tree, i + 1
        if t in UNARY:
            child, i = unit(i + 1)
            return (t, child), i
        if t == 'X[!]':
            child, i = unit(i + 1)
            return ('!', ('X', no(child))), i
        if t in '01':
            return ('true' if t == '1' else 'false',), i + 1
        return ('ap', t.strip('"')), i + 1

    tree, end = level(0, 0)
    if end != len(tokens):
        raise ValueError(f'trailing tokens in {text}')
    return flat(tree)


def no(t):
    return t[1] if t[0] == '!' else ('!', t)


def flat(t):
    """`t` without double negations."""
    if t[0] == 'ap' or len(t) == 1:
        return t
    kids = [flat(c) for c in t[1:]]
    return no(kids[0]) if t[0] == '!' else (t[0], *kids)


def show(t):
    if t[0] == 'ap':
        return f'"{t[1]}"' if re.match('[FGXUWRMV]', t[1]) else t[1]
    if len(t) == 1:
        return t[0]
    if len(t) == 2:
        return f'{t[0]}{show(t[1])}' if t[0] == '!' else f'{t[0]}({show(t[1])})'
    return f'({show(t[1])} {t[0]} {show(t[2])})'


def places(t, path=()):
    yield path, t
    if t[0] != 'ap':
        for i, c in enumerate(t[1:], 1):
            yield from places(c, (*path, i))


def put(t, path, new):
    return new if not path else (*t[:path[0]], put(t[path[0]], path[1:], new), *t[path[0] + 1:])


def drafts(kind, t, atoms, rng):
    """Every tree that one fault of class `kind` makes of `t`, or a random
    one for `pair`."""
    if kind == 'pair':
        first = drafts(rng.choice(SINGLE), t, atoms, rng)
        if not first:
            return []
        return drafts(rng.choice(SINGLE), rng.choice(first), atoms, rng)
    out = []
    for path, s in places(t):
        op, kids = s[0], s[1:]
        new = []
        if kind == 'atom' and op == 'ap':
            new = [('ap', a) for a in atoms if a != s[1]]
        elif kind == 'negate' and op != '!' and len(s) > 1:
            new = [('!', s)]
        elif kind == 'boolop' and op in LOGIC:
            new = [(o, *kids) for o in LOGIC if o != op]
        elif kind == 'tempop' and op in ('F', 'G'):
            new = [('G' if op == 'F' else 'F', *kids)]
        elif kind == 'tempop' and op in TIME:
            new = [(o, *kids) for o in TIME if o != op]
        elif kind == 'dropcond' and op in ('&', '|'):
            new = list(kids)
        elif kind == 'dropcond' and op == '->':
            new = [kids[1]]
        elif kind == 'addcond' and op != '!':
            new = [(o, s, x) for o in ('&', '|') for a in atoms if ('ap', a) != s
                   for x in (('ap', a), ('!', ('ap', a)))]
        elif kind == 'implicit' and op in ('F', 'G'):
            new = [kids[0]]
        elif kind == 'extra' and op not in ('F', 'G', '!'):
            new = [('F', s), ('G', s)]
        elif kind == 'index':
            new = [kids[0]] if op == 'X' else [('X', s)] if op != '!' else []
        elif kind == 'regroup' and len(kids) == 2:
            a, b = kids
            if len(a) == 3:
                new.append((a[0], a[1], (op, a[2], b)))
            if len(b) == 3:
                new.append((b[0], (op, a, b[1]), b[2]))
        elif kind == 'scope' and op in ('F', 'G', 'X') and len(kids[0]) == 3:
            o, a, b = kids[0]
            new = [(o, (op, a), b), (o, a, (op, b))]
        elif kind == 'exclusive' and op == 'U':
            a, b = kids
            new = [(op, a, ('&', no(a), b))]
            if b[0] == '&' and no(a) in b[1:]:
                new = [(op, a, b[2] if b[1] == no(a) else b[1])]
        elif kind == 'swap' and op in ('->', *TIME):
            new = [(op, kids[1], kids[0])]
        out += [flat(put(t, path, n)) for n in new]
    return [d for d in dict.fromkeys(out) if d != t]


def spot(semantics, formulas, timeout=20):
    """For each formula, whether some word of the semantics satisfies it, or
    None when Spot gives up."""
    text = ''.join(f + '\n' for f in formulas)
    try:
        if semantics == 'finite':
            text = subprocess.run(['ltlfilt', '--from-ltlf', '-F', '-'], input=text, text=True,
                                  stdout=subprocess.PIPE, timeout=timeout, check=True).stdout
        r = subprocess.run(['ltlfilt', '-F', '-', '--format=%L', '--satisfiable'], input=text,
                           text=True, stdout=subprocess.PIPE, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    if r.returncode > 1:  # 1 says that no formula passed; 2 is an error
        return None
    found = {int(n) for n in r.stdout.split()}
    return [i + 1 in found for i in range(len(formulas))]


def relation(semantics, psi, phi):
    """How psi lies to phi; None when Spot gives up, `same` when equal."""
    p, f = show(psi), show(phi)
    r = spot(semantics, [f'({p}) & !({f})', f'({f}) & !({p})', f'({p}) & ({f})'])
    if r is None:
        return None
    extra, lost, both = r
    if not extra and not lost:
        return 'same'
    if not both:
        return 'disjoint'
    return 'stronger' if not extra else 'weaker' if not lost else 'incomparable'


def trivial(semantics, psi, runs, atoms):
    """Whether the initial letters of `runs` alone imply psi."""
    used = sorted({s[1] for _, s in places(psi) if s[0] == 'ap'})
    at = [atoms.index(a) for a in used]
    letters = {tuple(s[0][i] for i in at) for s, _ in runs}
    if len(letters) > 64:
        return False
    init = '|'.join('(' + '&'.join(('' if v == '1' else '!') + show(('ap', a))
                                   for a, v in zip(used, w)) + ')' for w in letters) or '1'
    r = spot(semantics, [f'({init}) & !({show(psi)})'])
    return r is not None and not r[0]


HEAD = ('name family backend model atoms phi property semantics psi fault relation '
        'fails split').split()


def fails(row):
    """Whether `exact --cost 0` refuted phi. No check means that phi is
    trivial, and an undecided one that the back end gave up."""
    return ('tiers' in row and row['cost'] is None and row['checks'] > 0
            and not row['tiers'][0]['undecided'])


def pick(drafts, rows, per_class, out):
    """Writes up to `per_class` drafts of each class whose phi fails, at most
    one per source, families in turn."""
    bad = {r['name'] for r in map(json.loads, open(rows)) if fails(r)}
    queues = defaultdict(lambda: defaultdict(list))
    for d in csv.DictReader(open(drafts), delimiter='\t'):
        if d['name'] in bad:
            queues[d['fault']][d['family']].append(d)
    for kind in CLASSES:
        done = set()
        turns = [q for q in queues[kind].values()]
        while any(turns) and len(done) < per_class:
            for q in turns:
                d = q.pop(0) if q else None
                name = d and d['name'].rsplit('~', 1)[0]
                if d is None or name in done or len(done) == per_class:
                    continue
                how = relation(d['semantics'], read(d['psi']), read(d['phi']))
                d['relation'] = how or 'unknown'
                if d['relation'] != 'same':
                    done.add(name)
                    out.writerow([name, *(d[k] for k in HEAD[1:])])
        print(kind, len(done), file=sys.stderr)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('sources')
    ap.add_argument('dir')
    ap.add_argument('--per-class', type=int, default=30)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--split', default='dev')
    ap.add_argument('--drafts', type=int, default=0)
    ap.add_argument('--pick')
    a = ap.parse_args()
    out = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
    out.writerow(HEAD)
    if a.pick:
        return pick(a.sources, a.pick, a.per_class, out)
    rng = random.Random(a.seed)
    rows = list(csv.DictReader(open(a.sources), delimiter='\t'))
    rng.shuffle(rows)
    # Families in turn, so that a large one does not fill a class.
    families = defaultdict(list)
    for r in rows:
        families[r['family']].append(r)
    order = [r for i in range(max(map(len, families.values())))
             for f in sorted(families) for r in families[f][i:i + 1]]
    cache = {}

    def load(r):
        if r['name'] not in cache:
            psi, runs, atoms = read(r['psi']), None, r['atoms'].split(',')
            if r['backend'] == 'traces':
                _, atoms, _, runs, _ = read_trace_set(f"{a.dir}/{r['model']}")
                fine = (all(holds(psi, w, atoms, r['semantics'] == 'finite') for w in runs)
                        and not trivial(r['semantics'], psi, runs, atoms))
                if not fine:
                    psi = None
            cache[r['name']] = psi, runs, atoms
        return cache[r['name']]

    for c, kind in enumerate(CLASSES):
        done = 0
        # Each class starts at another family.
        start = c * 5 % len(order)
        for r in order[start:] + order[:start]:
            if done >= a.per_class:
                break
            psi, runs, atoms = load(r)
            if psi is None:
                continue
            options = [d for _ in range(10 if kind == 'pair' else 1)
                       for d in drafts(kind, psi, atoms, rng)]
            rng.shuffle(options)
            if a.drafts:
                for i, phi in enumerate(options[:a.drafts]):
                    out.writerow([f"{r['name']}~{kind}~{i}", r['family'], r['backend'], r['model'],
                                  ','.join(atoms), show(phi), r['property'], r['semantics'],
                                  show(psi), kind, '', '', a.split])
                    done += 1
                continue
            for phi in options[:20]:
                fails = ''
                if runs is not None:
                    finite = r['semantics'] == 'finite'
                    bad = sum(not holds(phi, w, atoms, finite) for w in runs)
                    if bad == 0:
                        continue
                    fails = f'{bad / len(runs):.3f}'
                rel = relation(r['semantics'], psi, phi)
                if rel == 'same':
                    continue
                out.writerow([f"{r['name']}~{kind}", r['family'], r['backend'], r['model'],
                              ','.join(atoms), show(phi), r.get('property', ''), r['semantics'],
                              show(psi), kind, rel or 'unknown', fails, a.split])
                sys.stdout.flush()
                done += 1
                break
        print(kind, done, file=sys.stderr)


if __name__ == '__main__':
    main()
