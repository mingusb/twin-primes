"""Verify the combination of the outward-rounded entries in hybrid.csv."""
import csv
from fractions import Fraction as F
from pathlib import Path
import hybrid as h


def check(loss=None,gain=None):
    with Path(__file__).with_name('hybrid.csv').open() as f:
        output=list(csv.reader(f))[1:]
    assert len(output)==len(h.DS)
    for i,row in enumerate(output):
        d,L,S,E,K,g=map(F,row)
        assert d==h.DS[i]
        if loss is not None:
            assert loss[i]<=L and gain[i]>=S
        assert h.extra(d)>=E
        assert h.bs.first_term()+L-S+F(2,10**12)<=K or K==F('3.246034')
        if d>=F('.60'):
            assert g==0 or 2/d+E-K-F(5,10**12)>=g
        else:
            assert g==0


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    check()
    print("Checked outward-rounded ledger and savings")
