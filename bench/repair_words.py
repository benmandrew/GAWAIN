"""Evaluates formulas on many random words at once, for the repair scripts.

A formula is a tree of `repair_faults.read`. A value is one integer per
position, whose bit i is the truth on word i, so one pass decides a formula
on all words. Words are finite, or loop from a position that a batch shares.
"""
import random


def sample(atoms, semantics, per=256, seed=1):
    """Batches (start, values per atom); start is None for a finite word."""
    rng = random.Random(seed)
    out = []
    for length in (1, 2, 4, 7):
        for start in [None] if semantics == 'finite' else sorted({0, length // 2, length - 1}):
            for density in (0, 1, 2):
                def letter():
                    x = rng.getrandbits(per)
                    for _ in range(density):
                        x &= rng.getrandbits(per)
                    return x if rng.random() < .7 or not density else ~x & (1 << per) - 1
                out.append((start, {a: [letter() for _ in range(length)] for a in atoms}, length))
    return out


def near(run, start, atoms, keep=0, per=256, seed=1):
    """A batch of copies of `run`, a list of '0' and '1' strings over `atoms`,
    each with up to three values changed after the first `keep` letters."""
    rng = random.Random(seed)
    full = (1 << per) - 1
    letters = {a: [full if letter[i] == '1' else 0 for letter in run] for i, a in enumerate(atoms)}
    for copy in range(per):
        for _ in range(copy % 4 if len(run) > keep else 0):
            letters[rng.choice(atoms)][rng.randrange(keep, len(run))] ^= 1 << copy
    return start, letters, len(run)


def values(tree, batch, full):
    """Per position, the words of `batch` on which `tree` holds there."""
    start, letters, n = batch
    go = lambda t: values(t, batch, full)
    op = tree[0]

    def after(v, i, end):
        return v[i + 1] if i + 1 < n else end if start is None else v[start]

    def fix(a, b, init):
        v = [init] * n
        for _ in range(2):
            for i in reversed(range(n)):
                v[i] = b[i] | a[i] & after(v, i, init)
        return v
    if op == 'ap':
        return letters[tree[1]]
    if op == 'true':
        return [full] * n
    if op == 'false':
        return [0] * n
    a = go(tree[1])
    if op == '!':
        return [full ^ x for x in a]
    if op == 'X':
        return [after(a, i, full) for i in range(n)]
    if op == 'F':
        return fix([full] * n, a, 0)
    if op == 'G':
        return [full ^ x for x in fix([full] * n, [full ^ x for x in a], 0)]
    b = go(tree[2])
    if op == '&':
        return [x & y for x, y in zip(a, b)]
    if op == '|':
        return [x | y for x, y in zip(a, b)]
    if op == '->':
        return [(full ^ x) | y for x, y in zip(a, b)]
    if op == '<->':
        return [full ^ x ^ y for x, y in zip(a, b)]
    if op == 'U':
        return fix(a, b, 0)
    if op == 'W':
        return fix(a, b, full)
    if op == 'R':
        return fix(b, [x & y for x, y in zip(a, b)], full)
    raise ValueError(op)


def prints(tree, words, per=256):
    """The words on which `tree` holds, as one integer."""
    out = 0
    for batch in words:
        out = out << per | values(tree, batch, (1 << per) - 1)[0]
    return out
