"""Report the marginal effect of matched counts and shared errors.
The numerical experiment uses no prime-density or independence assumption.
The input list of translates is exhaustive. Reported weights are floating-point.
"""
from pathlib import Path
import argparse, json, subprocess, tempfile
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
import physical as ph
from tables import SHA

def collect(txt, x, exe, scratch):
    m,d,b,_ = ph.bank()
    w,y,z,info = ph.frame(txt,x)
    payload = ph.series([x,len(w)]) + ph.series(ph.H34)
    payload += ''.join(ph.series([len(q),*q]) for q in (m,d,b))
    payload += ''.join(ph.series(row) for row in zip(w,y,z,strict=True))
    path = scratch/f'{x}.lots'
    with path.open('w') as log:
        result = subprocess.run([str(exe)],input=payload,check=True,text=True,
                                stdout=subprocess.PIPE,stderr=log)
    ref = ph.record(x,info,result.stdout.splitlines())
    return ref,path

def parse(path):
    t = [[] for _ in range(3)]
    summaries = {}
    with open(path) as f:
        for l in f:
            tag,j,*r = l.split()
            j = int(j)
            if tag == 'S':
                summaries[j] = (float(r[0]),*map(int,r[1:5]),float(r[5]))
                continue
            assert tag=='W' and len(r)==4
            n,w,k,d = r
            t[j].append((int(n),float(w),int(k),int(d)))
    return t,summaries

def dual(w,k,d,limits):
    # Min c*M+u*E+h*F+sum (W_i-c-u*k_i-h*d_i)_+ over c,u,h >= 0.
    # For each (k,d), keep the decreasing list of weights. Each partial
    # sum gives an affine lower bound on the group's positive part.
    # Only active bounds enter the LP. Re-evaluate prices on all starts.
    if not len(w):
        return dict(upper=0.,prices=[0.,0.,0.])
    groups=defaultdict(list)
    for p,a,b in zip(w,k,d,strict=True):
        groups[int(a),int(b)].append(float(p))
    g=list(groups)
    K=np.array([[1,a,b] for a,b in g],dtype=float)
    vectors=[np.sort(groups[key])[::-1] for key in g]
    sums=[np.r_[0.,np.cumsum(ws)] for ws in vectors]
    vec=np.r_[limits,np.ones(len(g))]
    lines=set()
    prices=np.zeros(3)
    for _ in range(150):
        new=set()
        for i,(weight,cut) in enumerate(zip(vectors,K@prices,strict=True)):
            j=len(weight)-int(np.searchsorted(weight[::-1],cut,side='right'))
            if j:new.add((i,j))
        if new<=lines:break
        lines|=new
        mat=np.zeros((len(lines),len(vec)));rho=[]
        for r,(i,j) in enumerate(sorted(lines)):
            mat[r,:3]=-j*K[i];mat[r,i+3]=-1;rho.append(-sums[i][j])
        lp=linprog(vec,A_ub=mat,b_ub=rho,method='highs')
        if not lp.success: raise RuntimeError(lp.message)
        prices=np.maximum(lp.x[:3],0)
    else:
        raise ValueError('Convex price search did not converge')
    c,u,h=prices
    upper=float(np.maximum(0.,w-c-u*k-h*d).sum()+np.dot(limits,prices))
    return dict(upper=upper,prices=prices.tolist())

def analyze(ref,path):
    x=ref['x']
    stages,summary=parse(path)
    exact=ref['reference']
    tw,M=exact['twins'],exact['consecutive_156']
    out={}
    for j,name in enumerate(('base_2','bases_2_3','all_fermat')):
        norm,obs,near155,pairs,free,B=summary[j]
        tier=ref['tests'][name]
        E=tier['composites']
        F=pairs-tw
        assert obs==tier['both'] and 0<=F<=E and free<=E-F
        assert 2*F-1e-6<=(2*x+2)*B<=4*F+1e-6
        n,w,k,d=np.array(stages[j]).T
        assert np.all(np.diff(n)<0) and np.all(d<=k)
        w=w*1e6/norm
        # Data required for each successive calculation are recorded explicitly.
        uncounted=len(w)
        caps={
           'interior_only':dual(w,k,d,[uncounted,E,E]),
           'brun_reserve':dual(w,k,d,[uncounted,E,E-(2*x+2)*B/4]),
           'twin_reserve':dual(w,k,d,[uncounted,E,E-F]),
           'matched_counts':dual(w,k,d,[M,E,E]),
           'counts_brun':dual(w,k,d,[M,E,E-(2*x+2)*B/4]),
           'counts_twins':dual(w,k,d,[M,E,E-F])}
        assert abs(caps['interior_only']['upper']-tier['isolated_cap'])<1e-5
        assert all(c['upper']>=exact['consecutive_cost']-1e-5 for c in caps.values())
        for a,b in [('interior_only','brun_reserve'),('brun_reserve','twin_reserve'),
                    ('interior_only','matched_counts'),('matched_counts','counts_brun'),
                    ('counts_brun','counts_twins'),('twin_reserve','counts_twins')]:
            assert caps[a]['upper']+1e-5>=caps[b]['upper']
        out[name]=dict(errors=E,excess_pairs=F,excess_reciprocals=B,
                       free_interiors=free,observed_short_starts=near155,caps=caps)
    return dict(x=x,consecutive_156=M,actual_cost=exact['consecutive_cost'],tests=out)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('pdf',type=Path)
    p.add_argument('--cache',type=Path)
    p.add_argument('--out',type=Path,default=ph.root/'evidence/gap_joint.json')
    opt=p.parse_args()
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    txt=ph.read(opt.pdf)
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'joint'
        tmp=opt.cache or Path(d)
        tmp.mkdir(exist_ok=True,parents=True)
        subprocess.run(['g++','-std=c++17','-O3','-DTWIN_JOINT',
                        str(ph.root/'sieve154/window.cpp'),'-o',str(exe)],check=True)
        bands=[]
        for x in (10**7,2*10**7,4*10**7):
            ref,path=collect(txt,x,exe,tmp)
            (tmp/f'{x}.ref').write_text(json.dumps(ref,indent=2))
            item=analyze(ref,path)
            bands.append(item)
            print(x,[(k,round(t['upper'],5)) for k,t in item['tests']['base_2']['caps'].items()],flush=True)
    report=dict(pdf_sha256=SHA,units='parts per million of total weight',
       scope='finite floating point. Matched counts use the exact number of consecutive 156 gaps. '
             'A reserve uses an independently measured count or reciprocal sum of false twin pairs.',
       bands=bands)
    opt.out.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
