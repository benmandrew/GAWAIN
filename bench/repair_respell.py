#!/usr/bin/env python3
"""Writes the test trace-set faults with phi spelled otherwise by Spot
("Spelling" in docs/dev/exact.md).

    repair_respell.py FAULTS.tsv [LTLFILT FLAGS...] > TABLE

Each phi goes through one `ltlfilt --unabbreviate=M` exec with the flags
given: none for Spot's own printing, `-r` for its simplified form, and
`--nnf` for negation normal form. Every spelling means what phi means.
Needs Spot on PATH (`nix develop`).
"""
import csv
import subprocess
import sys


def main():
    rows = [r for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')
            if r['split'] == 'test' and r['backend'] == 'traces']
    spelt = subprocess.run(['ltlfilt', '--unabbreviate=M', *sys.argv[2:]],
                           input=''.join(r['phi'] + '\n' for r in rows),
                           capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(spelt) == len(rows)
    out = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), delimiter='\t', lineterminator='\n')
    out.writeheader()
    for r, phi in zip(rows, spelt):
        out.writerow(r | {'phi': phi})


if __name__ == '__main__':
    main()
