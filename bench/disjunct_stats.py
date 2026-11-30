#!/usr/bin/env python3
"""How often a repair is φ ∨ χ: the original property kept as a disjunct.

A repair φ' of this shape holds wherever φ does and adds the behaviour χ
on the side, the cheapest way to make φ hold on M, so a high share of
them is a sign of shallow repairs (the disjunct shape of `paper-shapes.csv`).
Nothing here assumes that φ implies φ'.

Reads DIR/instances.tsv and DIR/RUNS/*.json for the arms named, with φ
as the runs record it. Each
distinct repair is read in its simplified form where the run gives one,
split into its disjuncts (bench/ltl_tree.py, `disjuncts`), and counted as
φ ∨ χ when φ' ≡ φ ∨ χ for some candidate χ: the `or` of all its disjuncts
but one, or any subformula of φ' or of one of its disjuncts. φ' ≡ φ ∨ χ
holds when φ ⇒ φ', χ ⇒ φ' and φ' ⇒ φ ∨ χ, so a repair that φ does not
imply is never one, and its candidates are not asked. Implication is
bench/graded_stats.py's: LTL through `ltlfilt`, LTLf through `ltlf2dfa`,
with the cache in OUT/implications.json. An undecided pair counts as not
implied.

Writes OUT/disjunct-repairs.csv (one row per instance and distinct repair:
whether φ implies it, whether it is φ ∨ χ, and the first χ found) and
OUT/disjunct-instances.csv (one row per instance and arm), and prints per
arm: the share of all repairs that are φ ∨ χ (every repair of every run,
so a repair found on k seeds counts k times), the same over distinct
repairs, and the share of runs whose best repair (bench/graded_stats.py
`best_repair`) is φ ∨ χ. It then tests the first arm against each other
arm over the instances where both found a repair, paired by instance, on
the per-instance share of all repairs and of best repairs, with
bench/graded_stats.py's `describe`.

usage: disjunct_stats.py DIR OUT [--runs runs-30] [--arms tuned,mutation-tuned]
       [--filter REGEX] [--jobs J]
"""
import argparse
import concurrent.futures as cf
import csv
import re
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import graded_stats as G  # noqa: E402
import ltl_tree as T  # noqa: E402


def text(repair):
    """The form of a repair that is classified: the simplified one if any."""
    return repair.get('simplified') or repair['formula']


def candidates(tree):
    """The χ to try for φ' = tree, as formulas, the cheapest first."""
    ds = T.disjuncts(tree)
    out = []
    if len(ds) > 1:
        out += [T.disjoin(ds[:i] + ds[i + 1:]) for i in range(len(ds))]
    subs = set()
    for t in [tree] + ds:
        T.subtrees(t, subs)
    subs.discard(tree)
    out += sorted(subs - set(out), key=T.show)
    return [T.show(c) for c in out]


def classify(phi, formulas, finite):
    """{formula: (φ implies it, it is φ ∨ χ, the χ)} for one instance."""
    phi_imp = dict(zip(formulas, G.implications([(phi, f) for f in formulas], finite)))
    held = [f for f in formulas if phi_imp[f]]
    out = {f: (False, False, '') for f in formulas}
    for f, tree in zip(held, T.parse_all(held)):
        cs = candidates(tree)
        sub = G.implications([(c, f) for c in cs], finite)
        cs = [c for c, ok in zip(cs, sub) if ok]
        back = G.implications([(f, f'({phi}) | ({c})') for c in cs], finite)
        chi = next((c for c, ok in zip(cs, back) if ok), None)
        out[f] = (True, chi is not None, chi or '')
    return out


def main(argv):
    p = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    p.add_argument('dir', type=Path)
    p.add_argument('out', type=Path)
    p.add_argument('--runs', default='runs-30')
    p.add_argument('--arms', default='tuned,mutation-tuned',
                   help='comma-separated; the first is tested against each other')
    p.add_argument('--filter', default='', help='only instances whose name this regex matches')
    p.add_argument('--jobs', type=int, default=1, help='instances classified at once')
    args = p.parse_args(argv)
    arms = args.arms.split(',')
    rows = [r for r in csv.DictReader(open(args.dir / 'instances.tsv'), delimiter='\t')
            if re.search(args.filter, r['name'])]
    info = {r['name']: r for r in rows}
    phis = {}
    by = G.read_runs(args.dir / args.runs, info, phis)
    names = [n for n in info if all((n, a) in by for a in arms)]
    seeds = {n: sorted(set.intersection(*(set(by[(n, a)]) for a in arms))) for n in names}
    args.out.mkdir(parents=True, exist_ok=True)
    cache = args.out / 'implications.json'
    G.load_cache(cache)

    def measure(n):
        formulas = sorted({text(x) for a in arms for s in seeds[n] for x in by[(n, a)][s]})
        got = classify(phis[n], formulas, info[n].get('semantics') == 'finite')
        G.save_cache(cache, every=600)
        return got

    with cf.ThreadPoolExecutor(args.jobs) as pool:
        kinds = dict(zip(names, pool.map(measure, names)))
    G.save_cache(cache)

    rep_rows, inst_rows = [], []
    for n in names:
        for f, (imp, phi_or, chi) in sorted(kinds[n].items()):
            rep_rows.append({'instance': n, 'family': info[n]['family'], 'repair': f,
                             'phi_implies': int(imp), 'phi_or': int(phi_or), 'chi': chi})
        for a in arms:
            runs = [by[(n, a)][s] for s in seeds[n]]
            every = [kinds[n][text(x)][1] for reps in runs for x in reps]
            distinct = {text(x) for reps in runs for x in reps}
            tops = [kinds[n][text(G.best_repair(reps))][1] for reps in runs if reps]
            inst_rows.append({
                'instance': n, 'family': info[n]['family'], 'arm': a, 'runs': len(runs),
                'found': len(tops), 'repairs': len(every), 'phi_or': sum(every),
                'distinct': len(distinct),
                'distinct_phi_or': sum(kinds[n][f][1] for f in distinct),
                'phi_implies': sum(kinds[n][text(x)][0] for reps in runs for x in reps),
                'best_phi_or': sum(tops),
                'share': sum(every) / len(every) if every else None,
                'best_share': sum(tops) / len(tops) if tops else None})
    for fname, data in (('disjunct-repairs.csv', rep_rows), ('disjunct-instances.csv', inst_rows)):
        with open(args.out / fname, 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=list(data[0]))
            w.writeheader()
            w.writerows(data)

    print(f'{len(names)} instances; {len(G.UNDECIDED)} implication pairs undecided, '
          f'read as not implied')
    for a in arms:
        mine = [r for r in inst_rows if r['arm'] == a]
        tot = {k: sum(r[k] for r in mine) for k in
               ('repairs', 'phi_or', 'distinct', 'distinct_phi_or', 'phi_implies', 'found',
                'best_phi_or')}
        print(f'\n{a}: φ ∨ χ in {tot["phi_or"]}/{tot["repairs"]} repairs '
              f'({tot["phi_or"] / max(tot["repairs"], 1):.3f}), '
              f'{tot["distinct_phi_or"]}/{tot["distinct"]} distinct per instance '
              f'({tot["distinct_phi_or"] / max(tot["distinct"], 1):.3f}), and the best repair of '
              f'{tot["best_phi_or"]}/{tot["found"]} runs '
              f'({tot["best_phi_or"] / max(tot["found"], 1):.3f}); φ implies '
              f'{tot["phi_implies"]}/{tot["repairs"]} repairs')
        shares = [r['share'] for r in mine if r['share'] is not None]
        if shares:
            print(f'  per-instance share of repairs: median {statistics.median(shares):.3f}, '
                  f'mean {statistics.mean(shares):.3f} over {len(shares)} instances')
    inst = {(r['instance'], r['arm']): r for r in inst_rows}
    for b in arms[1:]:
        print(f'\n{arms[0]} against {b}, paired by instance ({arms[0]} minus {b}):')
        for key, label in (('share', 'share of all repairs that are φ ∨ χ'),
                           ('best_share', 'share of runs whose best repair is φ ∨ χ')):
            d = [inst[(n, arms[0])][key] - inst[(n, b)][key] for n in names
                 if inst[(n, arms[0])][key] is not None and inst[(n, b)][key] is not None]
            print(f'  {label}: {G.describe(d)}')
    if G.HL_MISMATCH[0]:
        print(f'\n{G.HL_MISMATCH[0]} Hodges-Lehmann intervals disagree with the exact p at 0.05')


if __name__ == '__main__':
    main(sys.argv[1:])
