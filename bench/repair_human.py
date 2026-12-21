#!/usr/bin/env python3
"""Makes repair instances from students' wrong answers, in place of planted
faults ("Students' faults" in docs/dev/exact.md).

    repair_human.py SHEETS OUT [--words N] [--seed S] > TABLE

SHEETS is the folder `Little-Tricky-Logic-Coded-Responses_tsv` of the
artifact of Greenman et al., "Little Tricky Logic" (Zenodo 16756051). Its
English-to-LTL sheets of rounds 2 to 4 give, per answer, the formula the
prompt asked for (psi), the student's formula (phi), and the misconception
codes. Round 1 is left out, as the paper leaves it out.

Answers are in Forge syntax. `spot_text` turns one into Spot's: the red
light (`Red in Panel.lit`, `red`, `engine`) is the atom r, the blue light
(`light` in round 4) is b, and `always`, `eventually`, `after`, `until`,
`implies`, `and`, `or`, `not` become G, F, X, U, ->, &, |, !. An answer
that uses past operators or any other word, or that Spot cannot parse, is
dropped. Forge and Spot both bind & tighter than ->, and prefix operators
tighter than binary ones, so the reading should agree; the sheets' correct
answers check that (`--check`).

For each prompt, OUT/PROMPT.trace holds N random lassos on which psi holds,
and each instance adds one word of psi & !phi from Spot, so phi fails on the
set and psi holds on it. An answer that psi implies holds on every word psi
allows, so no trace set separates it, and it is counted but not written.
Equal answers to one prompt are written once. TABLE has the columns of
`repair_faults.py`; `fault` is the codes joined by `+`, and `split` is
`test`. Needs Spot on PATH (`nix develop`).

    repair_human.py SHEETS --check

prints, per round, how many answers marked correct translate to a formula
equal to psi.
"""
import argparse
import csv
import random
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

from ltl_tree import holds, parse_text
from repair_faults import HEAD, spot

ROUNDS = ('r2', 'r3', 'r4')
CODES = ('BP', 'BSI', 'BSQ', 'IF', 'IG', 'OI', 'WU', 'EU', 'XX', 'RV', 'Scope')
WORDS = {'always': 'G', 'eventually': 'F', 'after': 'X', 'next_state': 'X', 'next': 'X',
         'until': 'U', 'never': 'G !', 'implies': '->', 'iff': '<->', 'and': '&', 'or': '|', 'not': '!',
         'g': 'G', 'f': 'F', 'x': 'X', 'u': 'U', 'xx': 'X X', 'true': 'true', 'false': 'false',
         'r': 'r', 'b': 'b', 'red': 'r', 'engine': 'r', 'blue': 'b', 'light': 'b'}


def spot_text(answer):
    """Spot's spelling of a Forge answer, or None when it has other words."""
    t = answer.replace('\\n', ' ').lower()
    nexts = lambda m: ' X' * len(m[2])
    t = re.sub(r"(\w+)\s+not\s+in\s+panel\.lit('*)", lambda m: f'({nexts(m)} not {m[1]})', t)
    t = re.sub(r"(\w+)\s+in\s+panel\.lit('*)", lambda m: f'({nexts(m)} {m[1]})', t)
    t = t.replace('{', '(').replace('}', ')').replace('=>', '->').replace('&&', '&')
    t = t.replace('||', '|')
    out = []
    for m in re.finditer(r'[a-z_]+|->|<->|[()!&|]|\S', t):
        w = m[0]
        if w[0].isalpha() or w[0] == '_':
            if w not in WORDS:
                return None
            w = WORDS[w]
        elif w not in ('->', '<->', '(', ')', '!', '&', '|'):
            return None
        out.append(w)
    return ' '.join(out) or None


def canonical(texts):
    """`ltlfilt -p` of each text, or None where Spot cannot parse it."""
    out = []
    for t in texts:
        r = subprocess.run(['ltlfilt', '-p', '-f', t], capture_output=True, text=True, timeout=20)
        out.append(r.stdout.strip() if r.returncode == 0 and r.stdout.strip() else None)
    return out


def sheets(folder):
    """(round, row) for every English-to-LTL answer of rounds 2 to 4."""
    for rnd in ROUNDS:
        rows = list(csv.reader(open(Path(folder) / f'{rnd} EL.tsv'), delimiter='\t'))
        head = rows[1]
        for r in rows[2:]:
            if len(r) >= len(head) and r[head.index('Answer')].strip():
                yield rnd, dict(zip(head, r))


def word(formula, atoms):
    """A lasso of Spot's on which formula holds, as (states, k) over atoms."""
    r = subprocess.run(['ltl2tgba', '-f', formula, '--stats=%w'], capture_output=True,
                       text=True, timeout=60)
    text = r.stdout.strip()
    if not text:
        return None
    stem, _, loop = text.partition('cycle{')
    cells = [c for c in stem.split(';') if c.strip()]
    cycle = [c for c in loop.rstrip('}').split(';') if c.strip()]
    state = lambda c: ''.join('1' if re.search(rf'(?<![!\w]){a}(?!\w)', c) else '0' for a in atoms)
    return [state(c) for c in cells + cycle], len(cells)


def finite_word(psi, phi, atoms):
    """The first finite word, by length up to 5, where psi holds and phi fails."""
    for n in range(1, 6):
        for code in range(2 ** (n * len(atoms))):
            bits = format(code, f'0{n * len(atoms)}b')
            w = ([bits[i:i + len(atoms)] for i in range(0, len(bits), len(atoms))], None)
            if holds(psi, w, atoms, True) and not holds(phi, w, atoms, True):
                return w
    return None


def lassos(psi, n, rng, atoms=('r', 'b'), finite=False):
    """n random words over atoms on which psi holds: lassos, or finite words."""
    out, tries = [], 0
    while len(out) < n and tries < 100000:
        tries += 1
        p = rng.choice((0.1, 0.3, 0.5, 0.7, 0.9))
        stem, loop = rng.randint(0, 4), rng.randint(1, 4)
        states = [''.join('1' if rng.random() < p else '0' for _ in atoms)
                  for _ in range(stem + loop)]
        w = (states, None if finite else stem)
        if holds(psi, w, list(atoms), finite) and w not in out:
            out.append(w)
    return out


def show_trace(states, k):
    return ' '.join(states if k is None else states[:k] + ['|'] + states[k:])


FM_ATOMS = {'rgb': {'red': 'r', 'r': 'r', 'R': 'r', 'green': 'g', 'g': 'g', 'blue': 'b',
                    'b': 'b', 'B': 'b'},
            'el': {'engine': 'e', 'engineon': 'e', 'e': 'e', 'E': 'e', 'light': 'l', 'l': 'l',
                   'L': 'l'}}
FM_WORDS = {'not': '!', 'and': '&', 'or': '|', 'implies': '->', 'true': 'true', 'false': 'false',
            'G': 'G', 'F': 'F', 'U': 'U', 'W': 'W'}
FM_SYMBOLS = {'==>': '->', '=>': '->', '->': '->', '<=>': '<->', '<->': '<->', '&&': '&',
              '&': '&', '/\\': '&', '||': '|', '|': '|', '\\/': '|', '!': '!', '~': '!',
              '(': '(', ')': ')'}


def fm_text(answer, atoms, finite):
    """Spot's spelling of an answer of the FM 2024 surveys, or None. The
    surveys' X is the strong next, X[!] in Spot's LTLf, and Xw the weak one."""
    nexts = {'X': 'X[!]' if finite else 'X', 'Xw': 'X'}
    out = []
    for m in re.finditer(r'==>|=>|->|<=>|<->|&&|\|\||/\\|\\/|[A-Za-z_]\w*|\S', answer):
        w = m[0]
        if w in FM_SYMBOLS:
            out.append(FM_SYMBOLS[w])
        elif w in FM_WORDS or w.lower() in ('not', 'and', 'or', 'implies', 'true', 'false'):
            out.append(FM_WORDS.get(w, FM_WORDS.get(w.lower())))
        elif w in nexts:
            out.append(nexts[w])
        elif w in atoms or w.lower() in atoms:
            out.append(atoms.get(w, atoms.get(w.lower())))
        else:
            ops = re.match(r'((?:Xw|[GFX])+)(.*)$', w)
            if not ops or (ops[2] and ops[2] not in atoms and ops[2].lower() not in atoms):
                return None
            out += [nexts.get(o, o) for o in re.findall(r'Xw|[GFX]', ops[1])]
            if ops[2]:
                out.append(atoms.get(ops[2], atoms.get(ops[2].lower())))
    return ' '.join(out) or None


def ltt(folder):
    """The answers of Little Tricky Logic, rounds 2 to 4, as records."""
    for rnd, d in sheets(folder):
        yield {'group': f'ltt-{rnd}', 'semantics': 'infinite', 'atoms': ['r', 'b'],
               'psi': spot_text(d['Expected']), 'phi': spot_text(d['Answer']),
               'ok': d['Ok'].strip() == '1',
               'codes': '+'.join(c for c in CODES if d.get(c, '').strip()) or 'none'}


def fm(folder):
    """The write-a-formula answers of the FM 2024 artifact, as records. FOLDER
    holds one folder per group with its spreadsheet's tabs as CSV files. An
    LTLf tab gives each prompt twice, for LTL and then for LTLf, where `same`
    repeats the LTL answer or the LTL expected formula."""
    tabs = [(g, t) for g in ('a23', 'a24', 'ftai23', 'b22')
            for t in sorted((Path(folder) / g).glob('*.csv'))
            if 'write' in t.name or 'eng->ltl' in t.name]
    for group, tab in tabs:
        atoms = FM_ATOMS['el' if group == 'b22' else 'rgb']
        rows = list(csv.reader(open(tab)))
        head = rows[1]
        codes = head[head.index('?') + 1:head.index('Answer')]
        first = {}
        for r in rows[2:]:
            d = dict(zip(head, r))
            if not d.get('Answer', '').strip():
                continue
            key = (d['ID'], d['Formula'])
            finite = key in first
            answer, expected = d['Answer'], d['Expected']
            if finite:
                answer = first[key]['Answer'] if answer.strip() == 'same' else answer
                expected = first[key]['Expected'] if expected.strip() == 'same' else expected
            else:
                first[key] = d
            if expected.strip() == 'inexpressible':
                continue
            yield {'group': f'fm-{group}-{"ltlf" if finite else "ltl"}',
                   'semantics': 'finite' if finite else 'infinite',
                   'atoms': sorted(set(atoms.values())),
                   'psi': fm_text(expected, atoms, finite), 'phi': fm_text(answer, atoms, finite),
                   'ok': d['Ok'].strip() == '1',
                   'codes': '+'.join(c for c in codes if d.get(c, '').strip()) or 'none'}


def check(records):
    """Per group, the correct answers that translate to a formula equal to psi."""
    seen = Counter()
    for d in records:
        if not d['ok']:
            continue
        psi, phi = canonical([d['psi'] or 'false', d['phi'] or ''])
        if phi is None:
            seen[d['group'], 'dropped'] += 1
            continue
        same = spot(d['semantics'], [f'!(({psi}) <-> ({phi}))'])
        seen[d['group'], 'equal' if same == [False] else 'different'] += 1
    for (group, what), n in sorted(seen.items()):
        print(group, what, n)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('sheets')
    p.add_argument('out', nargs='?')
    p.add_argument('--source', choices=('ltt', 'fm'), default='ltt')
    p.add_argument('--words', type=int, default=20)
    p.add_argument('--seed', type=int, default=1)
    p.add_argument('--check', action='store_true')
    a = p.parse_args()
    records = (ltt if a.source == 'ltt' else fm)(a.sheets)
    if a.check:
        return check(records)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    rng = random.Random(a.seed)
    tally, done, prompts = Counter(), {}, {}
    table = csv.DictWriter(sys.stdout, HEAD, delimiter='\t', lineterminator='\n')
    table.writeheader()
    for d in records:
        if d['ok']:
            continue
        sem, atoms, finite = d['semantics'], d['atoms'], d['semantics'] == 'finite'
        psi, phi = canonical([d['psi'] or 'false', d['phi'] or ''])
        if psi is None or phi is None:
            tally['dropped'] += 1
            continue
        found = spot(sem, [f'({psi}) & !({phi})', f'({phi}) & !({psi})', f'({psi}) & ({phi})'])
        if found is None:
            tally['undecided'] += 1
            continue
        extra, lost, both = found
        if not extra:
            tally['same' if not lost else 'implied by psi'] += 1
            continue
        key = (sem, psi, phi)
        if key in done:
            tally['repeated'] += 1
            continue
        if (sem, psi) not in prompts:
            prompts[sem, psi] = lassos(parse_text(psi), a.words, rng, atoms, finite)
        runs = prompts[sem, psi]
        psi_tree, tree = parse_text(psi), parse_text(phi)
        bad = (finite_word(psi_tree, tree, atoms) if finite
               else word(f'({psi}) & !({phi})', atoms))
        if bad is None:
            tally['no word'] += 1
            continue
        name = f'{d["group"]}-p{list(prompts).index((sem, psi))}-{len(done)}'
        runs = runs + [bad]
        fails = sum(not holds(tree, w, atoms, finite) for w in runs)
        with open(out / f'{name}.trace', 'w') as f:
            f.write(f'semantics {sem}\natoms {" ".join(atoms)}\nformula {psi}\n')
            f.writelines(f'+ {show_trace(*w)}\n' for w in runs)
        how = 'disjoint' if not both else 'weaker' if not lost else 'incomparable'
        done[key] = True
        tally['written'] += 1
        table.writerow({'name': name, 'family': d['group'].replace('-', '/', 1), 'backend': 'traces',
                        'model': f'../{out.name}/{name}.trace', 'atoms': ','.join(atoms),
                        'phi': phi, 'property': '', 'semantics': sem, 'psi': psi,
                        'fault': d['codes'], 'relation': how,
                        'fails': f'{fails / len(runs):.3f}', 'split': 'test'})
    print(dict(tally), file=sys.stderr)


if __name__ == '__main__':
    main()
