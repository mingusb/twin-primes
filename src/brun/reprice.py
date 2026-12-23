"""Replay a proposed witness with the unchanged external C_81a_v2 verifier.

This checks arithmetic. It does not prove analytic hypotheses on the
smoothed infinite sum. See the paper for the scope of smaller_tail.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import runpy

PIN = '581e347659053a2b818f8a2a9f428131afa55c06cc768f22417822c17bf19c3c'
WITNESS = (239890,567117,223854,2996248,3188976,2285278,2066339)


def read_result(path):
    if sha256(path.read_bytes()).hexdigest() != PIN:
        raise ValueError("Expected verify_c81a_v2.py in C_81a_v2 at 05916375")
    verify = runpy.run_path(str(path))['verify_c81a_v2']
    items = {}
    for name, args in [('source', ()), ('candidate', tuple(Q(n,10**6) for n in WITNESS))]:
        data = verify(*args)
        tail = Q(data['pole']) + Q(data['zeros'])
        exact = Q(int(data['upper_bound_exact_num']),int(data['upper_bound_exact_den']))
        if exact > tail + Q(data['B_rem']):
            raise ValueError("Inconsistent verifier rounding")
        item = dict(pole=data['pole'], zeros=data['zeros'], tail=str(tail))
        items[name] = item
    if Q(items['source']['tail']) > Q('0.2344526767'):
        raise ValueError("Original tail exceeds quoted bound")
    new = Q(items['candidate']['tail'])
    if new > Q('0.2344509868'):
        raise ValueError("Proposed target failed")
    study = json.loads(Path(__file__).with_name('expected-fine.json').read_text())
    if Q(study['maximum_finite_remainder'],study['scale']) + new >= Q('2.0760099553'):
        raise ValueError("Proposed combined bound failed")
    return items


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('verifier',type=Path)
    print(json.dumps(read_result(parser.parse_args().verifier),indent=2))
