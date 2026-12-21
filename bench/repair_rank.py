#!/usr/bin/env python3
"""Where psi stands in the solver's list ("Students' faults" and "Limits" in
docs/dev/exact.md).

    repair_rank.py SCORES.jsonl [--rows ROWS.jsonl] [--faults FAULTS.tsv]

SCORES is the output of repair_score.py on rows of `exact`. The solver's
list puts its tiers one after another, from the least cost, and each tier
strongest first. The script prints, over the instances with a proof, the
median, 75th, and 90th percentile of psi's place in that list among those
where it is listed, and the share of all instances where psi is in the
first 1, 5, and 10 places.

With ROWS, the rows SCORES was made from, it also prints the share where
psi comes first in the first tier when each tier is put in another order:
strongest first, agreeing most with phi on the sample words, and fewest
symbols first. With FAULTS, only the rows of its test split count.
"""
import argparse
import csv
import json
import re


def size(formula):
    return len(re.findall(r'[A-Za-z_][A-Za-z0-9_]*|[!&|<>UWRXFG-]+', formula))


ORDERS = {'strongest': lambda m: m['accepts'], 'agrees with phi': lambda m: -m['agrees'],
          'fewest symbols': lambda m: (size(m.get('short', m['formula'])), m['accepts'])}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('scores')
    p.add_argument('--rows')
    p.add_argument('--faults')
    a = p.parse_args()
    test = None
    if a.faults:
        test = {f['name'] for f in csv.DictReader(open(a.faults), delimiter='\t')
                if f['split'] == 'test'}
    scores = [s for s in map(json.loads, open(a.scores))
              if s['status'] == 'exact' and (test is None or s['name'] in test)]
    places = []
    for s in scores:
        before = 0
        for t in range(s['first'], len(s['members'])):
            if s['same'][t]:
                places.append(before + min(s['same'][t]) + 1)
                break
            before += s['members'][t]
    places.sort()
    n = len(scores)
    q = {f'p{int(f * 100)}': places[int(f * (len(places) - 1))] for f in (0.5, 0.75, 0.9)}
    print(f'{n} instances, psi listed on {len(places)}, place {q}, ' + ', '.join(
        f'first {k}: {100 * sum(p <= k for p in places) / n:.1f}%' for k in (1, 5, 10)))
    if a.rows:
        rows = {r['name']: r for r in map(json.loads, open(a.rows))}
        for name, key in ORDERS.items():
            hit = 0
            for s in scores:
                members = rows[s['name']]['tiers'][s['first']]['members']
                if members and min(range(len(members)), key=lambda i: key(members[i])) \
                        in s['same'][s['first']]:
                    hit += 1
            print(f'psi first in the first tier, {name} first: {100 * hit / n:.1f}%')


if __name__ == '__main__':
    main()
