"""Run --all to recompute all inputs to the analytic bound, serially."""
import argparse
import csv
from fractions import Fraction as F
from pathlib import Path
import hybrid,check_table,eight,extended,prices,fine_four,buchstab,actual_q,ledger
from certify import endpoint

root=Path(__file__).resolve().parent


def price_checks():
    for step in (1,5):
        with (root/f'prices{step}.csv').open() as f:
            output=list(csv.reader(f))[1:]
        for line,data in zip(output,prices.costs(step),strict=True):
            assert line==[str(x) for x in data]
    print("Combined known-factor tables match",flush=True)


def slot_check():
    p=extended.setup()
    for filename,begin,end in [('slots5.csv',80,350),('slots_extra.csv',350,410)]:
        with (root/filename).open() as f: lines=list(csv.reader(f))
        if filename=='slots5.csv':lines=lines[1:]
        for n,line in zip(range(begin,end,5),lines,strict=True):
            assert line==[str(x) for x in extended.row(n,n+5,p)]
            print('Known exponent through',n+5,flush=True)


def final_arithmetic():
    # All displayed numbers used here were rounded separately, outwards.
    g=F('15.430528360332')
    e=F('.003450184851')
    c=F('.032613540979')
    j=F('.011307568449')
    q4=F('.031272407291')
    q2=F('.009975512705')
    m=F('.192421369233')
    credit=F('.002161393113')
    pay=F('.620769693300')
    # A slightly coarser payment endpoint follows from rounding m and credit first.
    coarse_pay=F('3.237328')*m-credit
    assert coarse_pay <= F('.620769693304')
    assert q4+q2==F('.041247919996')
    for use in (coarse_pay,pay):
        pre=g+e+use-2*(c+j)+F(5,10**10)
        ans=(pre-2*(q4+q2))/5
        print('Subtotal before 2Q <=',endpoint(pre,False),
              'final <=',endpoint(ans,False),flush=True)
        assert ans < F('3.176883')


def all_inputs():
    base=hybrid.bs.run()
    saved=hybrid.gn.integral()
    assert base<F("3.265636119") and saved>F(".0196025416")
    assert 2*500*20/F(90*eight.factorial(89)) < F(1,10**12)
    assert base-saved+F(1,10**12) < F("3.246034")
    euler=eight.gamma_upper()
    initial=eight.anchor()
    delta=eight.triple()
    err=F(1,10**10)
    assert 2*500*50*10**2*2/F(39*eight.factorial(38)) < err
    assert initial+delta+err <= ledger.G
    assert ledger.G*euler < F('27.482889')
    print('Eight-integral bound passed',flush=True)
    check_table.check(hybrid.third(),hybrid.fourth())
    slot_check()
    price_checks()
    analytic()


def analytic():
    p,b=buchstab.tables()
    g=fine_four.fourth()
    assert g>=F('.031272407291')
    init=[(F(i,100),b[0][1]) for i in range(105,230,5)]
    q=actual_q.compute(init+b)
    assert q>=F('.009975512705')
    xp=ledger.raw()
    assert max(xp[210:275])<=ledger.K*ledger.unit
    assert max(xp[200:211])<=ledger.KE*ledger.unit
    pre=ledger.calculate(p,21000,26231,27420,step=50)
    assert pre <= F('15.966906020124')
    ans=(pre-2*(q+g))/5
    assert ans < F('3.176883')
    print('Recomputed final bound <=',endpoint(ans,False),flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    parser=argparse.ArgumentParser()
    tier=parser.add_mutually_exclusive_group()
    tier.add_argument('--all',action='store_true',help='Recompute every integral and table')
    tier.add_argument('--ledger',action='store_true',help='Recompute price combinations and final integral terms')
    args=parser.parse_args()
    final_arithmetic()
    if args.all:
        all_inputs()
    elif args.ledger:
        price_checks()
        analytic()
