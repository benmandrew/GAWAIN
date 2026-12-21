#!/usr/bin/env python3
"""The RERS rows of the fault table with every atom of the model.

    repair_full.py [--faults TSV] > TABLE

Each RERS row keeps its fault, and its `atoms` become every `p_` name that
the model's Promela file defines, in place of the 8 of the main tables.
"""
import argparse
import csv
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--faults', default=HERE / 'results/repair-faults.tsv')
    a = p.parse_args()
    rows = list(csv.DictReader(open(a.faults), delimiter='\t'))
    out = csv.DictWriter(sys.stdout, rows[0].keys(), delimiter='\t', lineterminator='\n')
    out.writeheader()
    for r in rows:
        if r['family'].startswith('rers'):
            text = (HERE / 'data/repair' / r['model']).read_text()
            r['atoms'] = ','.join(re.findall(r'^#define\s+(p_\w+)\s', text, re.M))
            out.writerow(r)


if __name__ == '__main__':
    main()
