#!/usr/bin/env python3
"""Makes repair instances from the Trash LTL exercise of Alloy4Fun, grounded
to propositional LTL ("Students' faults" in docs/dev/exact.md).

    repair_alloy.py SUBMISSIONS.json OUT [--files N] [--words K] [--seed S] > TABLE
    repair_alloy.py SUBMISSIONS.json --check [--files N]

SUBMISSIONS is `9jPK8KBWzjFmBx4Hb.json` of the Alloy4Fun dataset (Zenodo
4676413), one JSON object per line. Each object is a whole model sent by a
student, the command run (`propNOk`, a check against a hidden answer), and
`sat`, which is 1 when the check found a counterexample. The hidden answers
are not released, so psi is the student's own later fix: the first entry
below a failing one, along `derivationOf`, that passes the same check.
Alloy proved every passing answer equal to the hidden one in its scope.

`ground` turns a predicate body into LTL over N files: e_i (file i exists),
t_i (in Trash), p_i (Protected), and l_i_j (file i links to j). It reads
quantifiers over unary sets, `in`, `=`, `some`, `no`, `one`, `lone`, the
set operators + - & . ~ ^ *, primes, and the future operators. A body with
past operators, cardinality, `let`, or a call is dropped. The signature's
facts (Trash and Protected are files, a link joins two files, and a file has
at most one link) are the invariant INV, and every word of a trace set
satisfies G INV. Spot simplifies each grounded formula (`ltlfilt -r`, with
M spelled out, as the solver lacks it), the same way for phi and psi.

For each predicate, OUT/PRED.trace holds K words of Spot's on which psi and
G INV hold, each forced apart by two random literals, and each instance adds
one word of psi & G INV & !phi. An answer that psi & G INV implies cannot be
told apart by any model of the exercise, and is counted but not written.
`--check` prints, per predicate, how many passing answers ground to a
formula equal to the first one under G INV. Needs Spot on PATH.
"""
import argparse
import csv
import json
import random
import re
import subprocess
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from ltl_tree import holds, parse_text
from repair_faults import HEAD, spot
from repair_human import show_trace

TOKEN = re.compile(r"\s*(<=>|=>|&&|\|\||!=|[A-Za-z_][\w]*|\d+|[!=+\-&.~^*(){}|:,'#<>])")
UNARY_TIME = {'always': 'G', 'eventually': 'F', 'after': 'X'}
BINARY_TIME = {'until': 'U', 'releases': 'R'}
PAST = {'since', 'once', 'historically', 'before', 'triggered', 'let', '#'}
QUANT = ('all', 'some', 'no', 'one', 'lone')


class Unsupported(Exception):
    """A construct outside the fragment that `ground` reads."""


def AND(xs):
    xs = [x for x in xs if x != 'true']
    if 'false' in xs:
        return 'false'
    return 'true' if not xs else xs[0] if len(xs) == 1 else '(' + ' & '.join(xs) + ')'


def OR(xs):
    xs = [x for x in xs if x != 'false']
    if 'true' in xs:
        return 'true'
    return 'false' if not xs else xs[0] if len(xs) == 1 else '(' + ' | '.join(xs) + ')'


def NOT(x):
    return {'true': 'false', 'false': 'true'}.get(x, f'!{x}')


def IMP(a, b):
    return OR([NOT(a), b])


class Ground:
    """A parser of one predicate body that grounds it as it reads."""

    def __init__(self, text, n):
        self.toks = TOKEN.findall(text)
        if ''.join(self.toks).replace(' ', '') != re.sub(r'\s+', '', text):
            raise Unsupported('characters')
        if PAST & set(self.toks):
            raise Unsupported('past or cardinality')
        self.k, self.n = 0, n
        u = range(n)
        self.rel = {'File': {(i,): f'e{i}' for i in u}, 'Trash': {(i,): f't{i}' for i in u},
                    'Protected': {(i,): f'p{i}' for i in u},
                    'link': {(i, j): f'l{i}_{j}' for i in u for j in u}}
        self.rel['univ'] = self.rel['File']
        self.rel['iden'] = {(i, i): f'e{i}' for i in u}
        self.rel['none'] = {}

    def peek(self, d=0):
        return self.toks[self.k + d] if self.k + d < len(self.toks) else None

    def take(self, want=None):
        t = self.peek()
        if want is not None and t != want:
            raise Unsupported(f'expected {want} at {t}')
        self.k += 1
        return t

    def body(self, env=None):
        env = env or {}
        parts = []
        while self.peek() not in (None, '}'):
            parts.append(self.formula(env))
        return AND(parts)

    def formula(self, env):
        return self.disj(env)

    def disj(self, env):
        x = [self.iff(env)]
        while self.peek() in ('||', 'or'):
            self.take()
            x.append(self.iff(env))
        return OR(x)

    def iff(self, env):
        a = self.imp(env)
        while self.peek() in ('<=>', 'iff'):
            self.take()
            b = self.imp(env)
            a = OR([AND([a, b]), AND([NOT(a), NOT(b)])])
        return a

    def imp(self, env):
        a = self.conj(env)
        if self.peek() in ('=>', 'implies'):
            self.take()
            b = self.imp(env)
            if self.peek() == 'else':
                self.take()
                c = self.imp(env)
                return AND([IMP(a, b), IMP(NOT(a), c)])
            return IMP(a, b)
        return a

    def conj(self, env):
        x = [self.timebin(env)]
        while self.peek() in ('&&', 'and'):
            self.take()
            x.append(self.timebin(env))
        return AND(x)

    def timebin(self, env):
        a = self.unary(env)
        while self.peek() in BINARY_TIME:
            op = BINARY_TIME[self.take()]
            b = self.unary(env)
            a = f'({a} {op} {b})'
        return a

    def unary(self, env):
        t = self.peek()
        if t in ('!', 'not') and self.peek(1) not in ('in', '='):
            self.take()
            return NOT(self.unary(env))
        if t in UNARY_TIME:
            self.take()
            return f'{UNARY_TIME[t]}({self.unary(env)})'
        if t in QUANT and self.peek(2) in (':', ','):
            return self.quant(env)
        if t in QUANT and self.peek(1) == 'disj':
            raise Unsupported('disj')
        if t == '{':
            self.take()
            x = self.body(env)
            self.take('}')
            return x
        if t == '(':
            save = self.k
            try:
                self.take()
                x = self.formula(env)
                self.take(')')
                if self.peek() not in ('in', '=', '!=', '.', '+', '-', '&', "'", 'not', '!'):
                    return x
            except Unsupported:
                pass
            self.k = save
        return self.compare(env)

    def quant(self, env):
        q = self.take()
        names = [self.take()]
        while self.peek() == ',':
            self.take()
            names.append(self.take())
        self.take(':')
        dom = self.expr(env)
        if any(len(t) != 1 for t in dom):
            raise Unsupported('domain')
        rest = []
        if self.peek() == ',':
            self.take()
            rest = True
        if self.peek() == '|':
            self.take()
        elif self.peek() != '{':
            if not rest:
                raise Unsupported('quantifier body')
        return self.bind(q, names, dom, env, rest)

    def bind(self, q, names, dom, env, rest):
        save, out = self.k, []
        for (i,) in dom:
            self.k = save
            inner = dict(env, **{names[0]: i})
            if len(names) > 1:
                body = self.bind('all' if q == 'all' else q, names[1:], dom, inner, rest)
            elif rest:
                body = self.quant_more(q, inner)
            else:
                body = self.unary_body(inner)
            out.append((dom[(i,)], body))
        if q == 'all':
            return AND([IMP(c, b) for c, b in out])
        some = OR([AND([c, b]) for c, b in out])
        if q == 'some':
            return some
        if q == 'no':
            return NOT(some)
        lone = AND([NOT(AND([a[0], a[1], b[0], b[1]])) for a, b in combinations(out, 2)])
        return lone if q == 'lone' else AND([some, lone])

    def quant_more(self, q, env):
        if q != 'all' and q != 'some':
            raise Unsupported('mixed declarations')
        names = [self.take()]
        while self.peek() == ',':
            self.take()
            names.append(self.take())
        self.take(':')
        dom = self.expr(env)
        rest = False
        if self.peek() == ',':
            self.take()
            rest = True
        elif self.peek() == '|':
            self.take()
        return self.bind(q, names, dom, env, rest)

    def unary_body(self, env):
        if self.peek() == '{':
            self.take()
            x = self.body(env)
            self.take('}')
            return x
        return self.formula(env)

    def compare(self, env):
        t = self.peek()
        if t in ('some', 'no', 'one', 'lone'):
            self.take()
            e = self.expr(env)
            some = OR(list(e.values()))
            if t == 'some':
                return some
            if t == 'no':
                return NOT(some)
            lone = AND([NOT(AND([a, b])) for a, b in combinations(e.values(), 2)])
            return lone if t == 'lone' else AND([some, lone])
        a = self.expr(env)
        neg = False
        if self.peek() in ('not', '!') and self.peek(1) in ('in', '='):
            self.take()
            neg = True
        op = self.take()
        if op not in ('in', '=', '!='):
            raise Unsupported(f'comparison {op}')
        b = self.expr(env)
        sub = lambda x, y: AND([IMP(c, y.get(t, 'false')) for t, c in x.items()])
        r = sub(a, b) if op == 'in' else AND([sub(a, b), sub(b, a)])
        return NOT(r) if neg or op == '!=' else r

    def expr(self, env):
        a = self.inter(env)
        while self.peek() in ('+', '-'):
            op = self.take()
            b = self.inter(env)
            if op == '+':
                a = {t: OR([a.get(t, 'false'), b.get(t, 'false')]) for t in {**a, **b}}
            else:
                a = {t: AND([c, NOT(b.get(t, 'false'))]) for t, c in a.items()}
        return a

    def inter(self, env):
        a = self.join(env)
        while self.peek() == '&':
            self.take()
            b = self.join(env)
            a = {t: AND([c, b[t]]) for t, c in a.items() if t in b}
        return a

    def join(self, env):
        a = self.prefix(env)
        while self.peek() == '.':
            self.take()
            b = self.prefix(env)
            out = defaultdict(list)
            for ta, ca in a.items():
                for tb, cb in b.items():
                    if ta[-1] == tb[0]:
                        out[ta[:-1] + tb[1:]].append(AND([ca, cb]))
            a = {t: OR(cs) for t, cs in out.items()}
        return a

    def prefix(self, env):
        t = self.peek()
        if t == '~':
            self.take()
            return {x[::-1]: c for x, c in self.prefix(env).items()}
        if t in ('^', '*'):
            self.take()
            r = self.prefix(env)
            closure = dict(r)
            for _ in range(self.n):
                step = defaultdict(list)
                for ta, ca in closure.items():
                    for tb, cb in r.items():
                        if ta[-1] == tb[0]:
                            step[ta[:-1] + tb[1:]].append(AND([ca, cb]))
                closure = {x: OR([closure.get(x, 'false'), *step.get(x, [])])
                           for x in {*closure, *step}}
            if t == '*':
                closure = {x: OR([closure.get(x, 'false'), self.rel['iden'].get(x, 'false')])
                           for x in {*closure, *self.rel['iden']}}
            return closure
        return self.postfix(env)

    def postfix(self, env):
        t = self.take()
        if t == '(':
            a = self.expr(env)
            self.take(')')
        elif t in env:
            a = {(env[t],): 'true'}
        elif t in self.rel:
            a = dict(self.rel[t])
        else:
            raise Unsupported(f'name {t}')
        while self.peek() == "'":
            self.take()
            a = {x: c if c in ('true', 'false') else f'X({c})' for x, c in a.items()}
        return a


def ground(text, n):
    g = Ground(text, n)
    f = g.body()
    if g.peek() is not None:
        raise Unsupported(f'trailing {g.peek()}')
    return f


def invariant(n):
    u = range(n)
    parts = [IMP(f't{i}', f'e{i}') for i in u] + [IMP(f'p{i}', f'e{i}') for i in u]
    parts += [IMP(f'l{i}_{j}', AND([f'e{i}', f'e{j}'])) for i in u for j in u]
    parts += [NOT(AND([f'l{i}_{j}', f'l{i}_{k}'])) for i in u for j, k in combinations(u, 2)]
    return AND(parts)


def atoms_of(n):
    u = range(n)
    return ([f'e{i}' for i in u] + [f't{i}' for i in u] + [f'p{i}' for i in u]
            + [f'l{i}_{j}' for i in u for j in u])


def simplify(texts):
    """Spot's simplified, fully parenthesised form of each formula."""
    r = subprocess.run(['ltlfilt', '-r', '-p', '--unabbreviate=M', '-F', '-'], input=''.join(t + '\n' for t in texts),
                       capture_output=True, text=True, timeout=600)
    lines = r.stdout.splitlines()
    if r.returncode != 0 or len(lines) != len(texts):
        raise RuntimeError(r.stderr)
    return lines


def predicate(code, name):
    m = re.search(r'pred\s+' + re.escape(name) + r'\s*\{(.*?)\n\}', code, re.S)
    return re.sub(r'//[^\n]*|--[^\n]*', ' ', m[1]).strip() if m else None


def pairs(path):
    """(predicate, phi body, psi body) for each failing check with a later fix."""
    rows = [json.loads(line) for line in open(path) if line.strip()]
    kids = defaultdict(list)
    for r in rows:
        kids[r['derivationOf']].append(r)
    for r in rows:
        cmd = r.get('cmd_n') or ''
        if r.get('sat') != 1 or not cmd.endswith('Ok'):
            continue
        todo, fix = list(kids[r['_id']]), None
        while todo:
            c = todo.pop(0)
            if c.get('cmd_n') == cmd and c.get('sat') == 0:
                fix = c
                break
            todo += kids[c['_id']]
        if fix:
            name = cmd[:-2]
            phi, psi = predicate(r['code'], name), predicate(fix['code'], name)
            if phi and psi:
                yield name, phi, psi


def word(formula, atoms):
    """A lasso of Spot's on which formula holds, over atoms."""
    r = subprocess.run(['ltl2tgba', '-f', formula, '--stats=%w'], capture_output=True,
                       text=True, timeout=120)
    text = r.stdout.strip()
    if not text:
        return None
    stem, _, loop = text.partition('cycle{')
    cells = [c for c in stem.split(';') if c.strip()]
    cycle = [c for c in loop.rstrip('}').split(';') if c.strip()]
    state = lambda c: ''.join('1' if re.search(rf'(?<![!\w]){a}(?!\w)', c) else '0'
                              for a in atoms)
    return [state(c) for c in cells + cycle], len(cells)


def words(psi, inv, atoms, k, rng):
    """k distinct words of psi & G inv, each with two random literals forced."""
    out = []
    for _ in range(8 * k):
        if len(out) == k:
            break
        extra = []
        for _ in range(2):
            a = rng.choice(atoms)
            lit = a if rng.random() < 0.5 else f'!{a}'
            extra.append(rng.choice([f'X[{rng.randint(0, 3)}] {lit}', f'F {lit}', f'G {lit}']))
        w = word(f'({psi}) & G({inv}) & {" & ".join(extra)}', atoms)
        if w and w not in out:
            out.append(w)
    return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument('submissions')
    p.add_argument('out', nargs='?')
    p.add_argument('--files', type=int, default=1)
    p.add_argument('--words', type=int, default=20)
    p.add_argument('--seed', type=int, default=1)
    p.add_argument('--check', action='store_true')
    a = p.parse_args()
    n, atoms, inv = a.files, atoms_of(a.files), invariant(a.files)
    tally, grounded = Counter(), []
    for name, phi, psi in pairs(a.submissions):
        try:
            grounded.append((name, ground(phi, n), ground(psi, n)))
        except (Unsupported, IndexError, KeyError, TypeError):
            tally['dropped'] += 1
    flat = simplify([f for _, x, y in grounded for f in (x, y)])
    grounded = [(g[0], flat[2 * i], flat[2 * i + 1]) for i, g in enumerate(grounded)]
    oracle = {}
    for name, _, psi in grounded:
        oracle.setdefault(name, psi)
    if a.check:
        seen = Counter()
        for name, _, psi in grounded:
            same = spot('infinite', [f'G({inv}) & !(({psi}) <-> ({oracle[name]}))'])
            seen[name, 'equal' if same == [False] else 'different'] += 1
        for k, v in sorted(seen.items()):
            print(*k, v)
        print(dict(tally), file=sys.stderr)
        return
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    rng = random.Random(a.seed)
    sets, done = {}, set()
    table = csv.DictWriter(sys.stdout, HEAD, delimiter='\t', lineterminator='\n')
    table.writeheader()
    for name, phi, psi in grounded:
        found = spot('infinite', [f'({psi}) & G({inv}) & !({phi})',
                                  f'({phi}) & G({inv}) & !({psi})',
                                  f'({psi}) & G({inv}) & ({phi})'])
        if found is None:
            tally['undecided'] += 1
            continue
        extra, lost, both = found
        if not extra:
            tally['same' if not lost else 'implied by psi'] += 1
            continue
        if (name, phi) in done:
            tally['repeated'] += 1
            continue
        if name not in sets:
            sets[name] = words(oracle[name], inv, atoms, a.words, rng)
        bad = word(f'({psi}) & G({inv}) & !({phi})', atoms)
        if bad is None:
            tally['no word'] += 1
            continue
        runs = sets[name] + [bad]
        tree = parse_text(phi)
        fails = sum(not holds(tree, w, atoms, False) for w in runs)
        label = f'a4f-n{n}-{name}-{len(done)}'
        with open(out / f'{label}.trace', 'w') as f:
            f.write(f'semantics infinite\natoms {" ".join(atoms)}\nformula {psi}\n')
            f.writelines(f'+ {show_trace(*w)}\n' for w in runs)
        done.add((name, phi))
        tally['written'] += 1
        how = 'disjoint' if not both else 'weaker' if not lost else 'incomparable'
        table.writerow({'name': label, 'family': f'alloy4fun/trash-n{n}', 'backend': 'traces',
                        'model': f'../{out.name}/{label}.trace', 'atoms': ','.join(atoms),
                        'phi': phi, 'property': '', 'semantics': 'infinite', 'psi': psi,
                        'fault': name, 'relation': how, 'fails': f'{fails / len(runs):.3f}',
                        'split': 'test'})
    print(dict(tally), file=sys.stderr)


if __name__ == '__main__':
    main()
