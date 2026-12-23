"""Measure the marginal value of each occupancy line on the entire table.

Keep both decade prices fixed, including in all one-line runs. All
amounts are integer multiples of 10^-30. Inputs are the packet sources.
"""
from pathlib import Path
import json
import argparse

from ramp import packets
from reconstruct import D, K, estimates, require, B0, LANES


def measure(src):
    certified=json.loads(Path(__file__).with_name("expected.json").read_text())
    weights=estimates()
    labels=['edges', *map(str, LANES),'combined']
    lo=[B0[0]]*len(labels)
    hi=[B0[1]]*len(labels)
    winners=[0]*len(weights)
    improves=[0]*len(weights)
    for g,ref in enumerate(certified["decades"]):
        u,v=ref["u"],ref["v"]
        x,y=u*u,v*v
        a=ref["start"]
        cost=[0]*len(labels)
        payment=[0]*len(labels)
        hist=[0]*len(weights)
        for path in sorted(src.glob(f'TallyS{g}G*.lean')):
            for start,width,counts in packets(path):
                require(a==start and width>0,'not a partition')
                for n in counts:
                    b=a+width
                    offsets=[max(0,3*D*(n-2*e)//r-1) for r,e in weights]
                    z=max(offsets)
                    require(2*z<=width,'infeasible')
                    idx=max(i for i,s in enumerate(offsets) if s==z)
                    hist[idx]+=1
                    if offsets.count(z)==1:
                        improves[idx]+=1
                    d=(a-1)*(b-1)
                    t=2*K*n
                    for i,j in enumerate([0,*offsets,z]):
                        r=max(a+j,min(u,b-j))
                        cost[i]+=t*(r*r+x)//r
                        r=a+j if d<=y else b-j
                        payment[i]+=(t*((a+b-1-r)*y+r*d)+d-1)//d
                    a=b
        require(hist==certified["lane_histograms"][g], 'allocation')
        require(a==ref["stop"],'cutoff')
        require(cost[-1]==ref["loBill"] and payment[-1]==ref["hiBill"],'bill mismatch')
        winners=[p+q for p,q in zip(winners,hist)]
        for i in range(len(labels)):
            lo[i]+=(cost[i]-K*ref["moment"])//x
            hi[i]+=(payment[i]-K*ref["moment"]+y-1)//y
    require(lo[-1]==max(lo) and hi[-1]==min(hi),'regression')
    return dict(scale=K, rows=sum(winners), selected=winners, strictly_best=improves,
                prices=[(d['u'],d['v']) for d in certified['decades']],
                bounds={k:dict(lower=l,upper=h,width=h-l) for k,l,h in zip(labels,lo,hi)},
                over_best_fixed_lower=lo[-1]-max(lo[1:-1]),
                over_best_fixed_upper=min(hi[1:-1])-hi[-1])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('packets',type=Path)
    print(json.dumps(measure(p.parse_args().packets),indent=2))
