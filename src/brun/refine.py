"""Recompute the smooth overlap with up to 32 settlements per data packet.

Generate arithmetic for Lean. Each reduction uses the original Table19
data. The numerical tail hypothesis stays separate from these files.
"""
from pathlib import Path
import argparse
import json
import re
from ramp import Y, K, ENTRY_B, TAIL, packets


def reward(a,w,ns):
    if a < 7*10**18 or not ns:
        return 0
    b = a + w*len(ns)
    x,y = Y-(a-1), Y+(a-1)
    z = y*y-x*x
    h = 2*((105*x*y**6+35*x**3*y**4+21*x**5*y**2+15*x**7)*z+105*x**9)
    q = 105*y**7*z
    den = 3500000000*q
    num = min(den,max(0,3501167594*q-10**10*h))
    return 2*K*sum(ns)*num**2*(3*den-2*num)//(b*den**3)


def subtotal(a,w,ns):
    if a < 69*10**17:
        return 0
    n = 32
    m = 31*n
    return sum(reward(a+w*i,w,ns[i:i+n]) for i in range(0,min(m,len(ns)),n)) + \
        reward(a+w*min(m,len(ns)),w,ns[m:])


HEADER = ['import FineKernel','import Table19','open PrimeWindows.checks',
          'namespace Table19','set_option maxHeartbeats 30000000',
          'set_option maxRecDepth 30000','']


def generate(data, out):
    # Different files allow the independent certificates to be checked in parallel.
    ps = sorted(data.glob('TallyS1G*.lean'))
    if len(ps) != 111:
        raise ValueError('Expected the 111 second-decade tables')
    out.mkdir(exist_ok=True,parents=True)
    paid = {}
    start = 10**18
    rows = 0
    parts = [list(HEADER) for _ in range(3)]
    for i,f in enumerate(ps):
        k = f.stem[5:]
        acc = 0
        for a,w,ns in packets(f):
            if a != start or w <= 0:
                raise ValueError('Noncontiguous table')
            rows += len(ns)
            acc += subtotal(a,w,ns)
            start += w*len(ns)
        paid[k] = acc
        parts[i%3].append(f'theorem fine{k} : reprice d{k} = {acc} := by decide +kernel')
    if start != Y:
        raise ValueError('Incomplete coverage')
    for i,lines in enumerate(parts):
        (out / f'FinePart{i}.lean').write_text('\n'.join(lines+['end Table19','']))
    root = (data/'Table19.lean').read_text()
    total = [f'import FinePart{i}' for i in range(3)]
    total += ['open PrimeWindows.checks','namespace Table19','',
        'theorem combineFine {s t : Book} {x y : Nat} (h : reprice s = x) (k : reprice t = y) :',
        '    reprice (.join s t) = x+y := by rw [reprice,h,k]','']
    for key,l,r in re.findall(r'^def d(Full1[LR]*) := Book.join d(\w+) d(\w+)$',root,re.M):
        paid[key] = paid[l]+paid[r]
        total.append(f'theorem fine{key} : reprice d{key} = {paid[key]} := combineFine fine{l} fine{r}')
    if paid['Full1'] != sum(v for k,v in paid.items() if k.startswith('S1G')):
        raise ValueError('Tree mismatch')
    total.extend(['#print axioms fineFull1','end Table19',''])
    (out/'FineTotal.lean').write_text('\n'.join(total))
    base = ENTRY_B-paid['Full1']
    return dict(scale=K,second_decade_blocks=rows,minimum_smooth_prefix=paid['Full1'],
                maximum_finite_remainder=base,assumed_smooth_tail=TAIL,
                upper_with_original_tail=base+TAIL)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packets',type=Path)
    parser.add_argument('out',type=Path)
    args = parser.parse_args()
    print(json.dumps(generate(args.packets,args.out),indent=2))
