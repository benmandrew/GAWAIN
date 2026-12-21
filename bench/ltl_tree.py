#!/usr/bin/env python3
"""LTL formulas as trees, for the analysis scripts that look inside a repair.

`parse_all` sends formulas through one `ltlfilt -p` exec, which prints each
fully parenthesised, and parses that output into nested tuples:
('ap', name), ('true',), ('false',), (op, child) for op in ! X X[!] F G,
(op, a, b) for op in -> <-> xor U R W M, and (op, a, b, ...) for the
n-ary & and |. Spot applies only its trivial identities on the way
(`a & false` is `false`), which hold under LTL and LTLf alike. `show`
prints a tree back in Spot's syntax, with X[!] kept.

`holds` evaluates a tree at the first position of one trace of a trace
set: a lasso (stem then loop) under LTL, or a finite word under LTLf,
where X is the weak next and X[!] the strong one, as in GAWAIN's trace
back end. `read_trace_set` reads a `.trace` file (docs/dev/trace-sets.md).

`disjuncts` splits a tree into the disjuncts it is an `or` of, through
->, negated conjunctions, and X, X[!] and F, which distribute over `or`.
"""
import re
import subprocess

UNARY = {'!', 'X', 'X[!]', 'F', 'G'}
BINARY = {'&', '|', '->', '<->', 'xor', 'U', 'R', 'W', 'M'}
TOKEN = re.compile(r'\s*(X\[!\]|<->|->|xor|"[^"]*"|[()!&|]|[A-Za-z_][A-Za-z0-9_.]*|[01])')
CONSTANT = {'true': 'true', '1': 'true', 'false': 'false', '0': 'false'}
PLAIN_AP = re.compile(r'[a-z_][A-Za-z0-9_]*$')


def parse_all(formulas):
    """Each formula as a tree, through one `ltlfilt -p` exec."""
    if not formulas:
        return []
    r = subprocess.run(['ltlfilt', '-p', '-F', '-'], input=''.join(f + '\n' for f in formulas),
                       capture_output=True, text=True, timeout=600)
    lines = r.stdout.splitlines()
    if r.returncode != 0 or r.stderr or len(lines) != len(formulas):
        raise RuntimeError(f'ltlfilt -p failed: {r.stderr}')
    return [parse_text(line) for line in lines]


def parse_text(text):
    """The tree of one line of `ltlfilt -p` output."""
    tokens, pos = [], 0
    text = text.rstrip()
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise ValueError(f'cannot read {text[pos:]!r} in {text!r}')
        tokens.append(m.group(1))
        pos = m.end()
    tree, k = _expr(tokens, 0)
    if k != len(tokens):
        raise ValueError(f'trailing tokens in {text!r}')
    return tree


def _expr(tokens, k):
    first, k = _unit(tokens, k)
    if k >= len(tokens) or tokens[k] not in BINARY:
        return first, k
    op, args = tokens[k], [first]
    while k < len(tokens) and tokens[k] == op:
        arg, k = _unit(tokens, k + 1)
        args.append(arg)
    if len(args) > 2 and op not in ('&', '|'):
        raise ValueError(f'unparenthesised chain of {op}')
    return (op, *args), k


def _unit(tokens, k):
    t = tokens[k]
    if t == '(':
        tree, k = _expr(tokens, k + 1)
        if tokens[k] != ')':
            raise ValueError('unbalanced parentheses')
        return tree, k + 1
    if t in UNARY:
        child, k = _unit(tokens, k + 1)
        return (t, child), k
    if t in CONSTANT:
        return (CONSTANT[t],), k + 1
    if t in BINARY or t == ')':
        raise ValueError(f'unexpected {t}')
    return ('ap', t.strip('"')), k + 1


def show(tree):
    """tree in Spot's syntax, fully parenthesised."""
    op = tree[0]
    if op == 'ap':
        name = tree[1]
        return name if PLAIN_AP.match(name) and name not in BINARY | UNARY else f'"{name}"'
    if op in ('true', 'false'):
        return op
    if op in UNARY:
        return f'{op}({show(tree[1])})'
    return f' {op} '.join(f'({show(c)})' for c in tree[1:])


def disjoin(trees):
    """The `or` of trees: false when there are none."""
    if not trees:
        return ('false',)
    return trees[0] if len(trees) == 1 else ('|', *trees)


def disjuncts(tree):
    """The disjuncts tree is an `or` of, as the PEREDUR-era classifier split
    them: | flattens, a -> b gives !a and b, !(a & b) gives !a and !b, and
    X, X[!] and F distribute over a split child."""
    op = tree[0]
    if op == '|':
        return [d for c in tree[1:] for d in disjuncts(c)]
    if op == '->':
        return disjuncts(('!', tree[1])) + disjuncts(tree[2])
    if op == '!' and tree[1][0] == '&':
        return [d for c in tree[1][1:] for d in disjuncts(('!', c))]
    if op in ('X', 'X[!]', 'F'):
        ds = disjuncts(tree[1])
        if len(ds) > 1:
            return [(op, d) for d in ds]
    return [tree]


def subtrees(tree, acc=None):
    """Every subtree of tree, tree included."""
    acc = set() if acc is None else acc
    acc.add(tree)
    if tree[0] != 'ap':
        for c in tree[1:]:
            subtrees(c, acc)
    return acc


def read_trace_set(path):
    """(semantics, atoms, psi, positives, negatives) of a `.trace` file. A
    trace is (states, k): states are bit strings over atoms, and k is the
    index where the loop starts, None for a finite word."""
    semantics, atoms, psi, pos, neg = None, [], None, [], []
    for line in open(path):
        line = line.rstrip('\n')
        if line.startswith('semantics '):
            semantics = line.split()[1]
        elif line.startswith('atoms '):
            atoms = line.split()[1:]
        elif line.startswith('formula '):
            psi = line[len('formula '):]
        elif line[:2] in ('+ ', '- '):
            (pos if line[0] == '+' else neg).append(read_trace(line[2:]))
    return semantics, atoms, psi, pos, neg


def read_trace(text):
    """(states, k) of a trace as a trace set writes it, without the sign."""
    states, k = [], None
    for t in text.split():
        if t == '|':
            k = len(states)
        else:
            states.append(t)
    return states, k


def holds(tree, trace, atoms, finite):
    """Whether tree holds at the first position of trace."""
    return _values(tree, trace, {a: i for i, a in enumerate(atoms)}, finite, {})[0]


def _values(tree, trace, index, finite, memo):
    """tree's truth value at each position of trace."""
    if tree in memo:
        return memo[tree]
    states, k = trace
    n = len(states)
    op = tree[0]
    if op == 'ap':
        j = index[tree[1]]
        out = [s[j] == '1' for s in states]
    elif op == 'true':
        out = [True] * n
    elif op == 'false':
        out = [False] * n
    else:
        c = [_values(t, trace, index, finite, memo) for t in tree[1:]]
        lasso = not finite and k is not None
        if op == '!':
            out = [not x for x in c[0]]
        elif op == '&':
            out = [all(x[i] for x in c) for i in range(n)]
        elif op == '|':
            out = [any(x[i] for x in c) for i in range(n)]
        elif op == '->':
            out = [not a or b for a, b in zip(c[0], c[1])]
        elif op == '<->':
            out = [a == b for a, b in zip(c[0], c[1])]
        elif op == 'xor':
            out = [a != b for a, b in zip(c[0], c[1])]
        elif op in ('X', 'X[!]'):
            last = c[0][k] if lasso else op == 'X'
            out = c[0][1:] + [last]
        else:
            # a U b = b | (a & X[!](a U b)), least; a R b = b & (a | X(a R b)),
            # greatest; W is the greatest U and M the least R. F and G are
            # true U and false R.
            if op == 'F':
                a, b, least, until = [True] * n, c[0], True, True
            elif op == 'G':
                a, b, least, until = [False] * n, c[0], False, False
            else:
                a, b = c
                least, until = {'U': (True, True), 'W': (False, True),
                                'R': (False, False), 'M': (True, False)}[op]
            out = [False] * n
            # One backward pass on a finite word; on a lasso, a first pass
            # from the fixpoint's bound at the loop's end, then a second
            # from the value the first gave the loop's start.
            end = not least
            for _ in range(2 if lasso else 1):
                nxt = end
                for i in range(n - 1, -1, -1):
                    out[i] = (b[i] or (a[i] and nxt)) if until else (b[i] and (a[i] or nxt))
                    nxt = out[i]
                if lasso:
                    end = out[k]
    memo[tree] = out
    return out
