"""Certificate from the pinned SY v2 PDF to the three score comparisons.

Use a full last-place unit on every printed A.20 entry. Verify the two
original and changed matrices and all three small Schur tests. Everything
after discovery is rational, including the two low projection bounds.
The analytic input statements are listed in the paper.
"""
import argparse
import json
import re
from fractions import Fraction as F
from pathlib import Path

import tables as tb
import gap_margin as gm
import renewal as r
import slices
import projection
import patch

ROOT = Path(__file__).resolve().parents[1]

import re
def table20(tex):
    rows = {}
    for group, p, flag, s in re.findall(r'^ *X([12]) +(\d+) +([ab]) +([-+e0-9. ]+) *$',tex,re.M):
        k = int(group), int(p), flag
        assert k not in rows
        rows[k] = [F(x)+tb.last_place(x) for x in s.split()]
    assert len(rows) == 504
    result = []
    for g in (1,2):
        values = []
        for i in range(126):
            a,b,c = rows[g,i,'a']
            d,e = rows[g,i,'b']
            assert min(b,c,d,e) >= 0
            # Sum of the site, radial and arithmetic charges. Retain
            # the larger of the arithmetic entry and the recomputation.
            u = b+c+max(d,e*F('8e-13'))
            values.append((-((-a*10**18)//1),-((-u*10**18)//1)))
        result.append(values)
    return result

def input_source(table):
    out = ['import GapRenewalBudget', '', '/-! Integer upper endpoints from Song--Yue A.20. For each of two',
           'transverse ranges and 126 longitudinal indices store a signed term',
           'and the sum of three absolute errors. One unit is 10^(-18). -/',
           'namespace PrimeWindows.Gap.FiniteRows', 'set_option maxRecDepth 5000', '']
    for j,rows in enumerate(table,1):
        out += ['def tile%d : List (ℤ × ℤ) := [' % j, ',\n'.join(
            '  '+','.join('(%d,%d)'%x for x in rows[k:k+2]) for k in range(0,126,2))+']','']
    out += ['def entries := tile1 ++ tile2', '',
            'theorem totals : tile1.length = 126 ∧ tile2.length = 126 ∧',
            '    (entries.map Prod.fst).sum = 954960134093291736 ∧',
            '    (entries.map Prod.snd).sum = 32064661048981 := by',
            '  decide +kernel', '', '#print axioms totals', 'end PrimeWindows.Gap.FiniteRows']
    return '\n'.join(out)+'\n'

DATA=((-23207485,-299065489,-96457477361645,-6495518595152),
      (0,1020643568,25183210018004,12726129342133),
      (0,0,11297512396165612,-6363667133683568),
      (0,0,0,11132950908279616))
def prices():
    A,B,C,a,b,c,d,e,f,g=map(lambda p:F(p,tb.DEN),[DATA[i][j] for i,j in [(0,0),(0,1),(1,1),(0,2),(0,3),(1,2),(1,3),(2,2),(2,3),(3,3)]])
    k=(A+2*B+C,-2*(B+C),C)
    mask=(2*a+e+f+b+c,-(f+b+c),g+2*d+f+b+c)
    return k,mask
def calculated(tex):

    k,w=prices()
    e={int(i):(F(int(l),10**25),F(int(h),10**25)) for i,l,h in re.findall(r'^ *E +([1-6]) +([0-9]{25,26}) +([0-9]{25,26}) *$',tex,re.M)}
    whole=sum(max(t*a,t*b) for t,(a,b) in zip(k,(e[1],e[5],e[6]),strict=True))
    l=list(map(F,('.00140741907','.00111962366','.00139660189','.06770427053','.04002914143')))
    g=slices.rows(tex)[1]
    m=[x+y for x,y in zip(l,g)]
    debit=sum(a*b for a,b in zip(w,m[:3],strict=True))
    num=F(".95551662473790042")-(F("128.4417320594")+F("8.492635000393"))/10**6-gm.trunc
    den=F(".954996331606238")+whole+debit/10**6
    return dict(m=[gm.up(x,11) for x in m], whole=gm.up(whole,19), debit=gm.up(debit,12), num=gm.lo(num,16),den=gm.up(den,16),score=gm.lo((num/den-1)*10**6,10),pair=gm.lo((num-den-F("2e-14"))*10**6/F("1.013366659"),10))

def schur(k, j):
    a,b,c,d,e,f,g = k
    a,d,e,g = a+j,d-j,e-j,g+j
    h=e*g-f*f
    assert e>0 and h>0
    return ((g*a*a-2*f*a*b+e*b*b)/h,(g*a*c-f*(a*d+b*c)+e*b*d)/h,(g*c*c-2*f*c*d+e*d*d)/h)


def heads(tex):
    m,p = tb.matrices(tex)
    d,q = patch.patch(tex,DATA)
    assert [tb.pivots(x) for x in (m,p,d,q)] == [98]*4
    def side(t):
        return [F(z,tb.DEN) for z in [*t[0][96:],*t[48][96:],*t[96][96:],t[97][97]]]
    x,y=side(m),side(d)
    assert all(m[i][j]==0 for i in range(96) if i not in (0,48) for j in (96,97))
    adj = [F(d[i][j]-m[i][j],tb.DEN) for i,j in ((0,0),(0,48),(48,48))]
    for name,z,t in [('GapBorder',y+adj,'change'),('GapEndpointPrice',x,'source')]:
        block=(ROOT/f'{name}.lean').read_text().split('def '+t+' :')[1].split('def '+('minus' if name=='GapBorder' else 'changed'))[0]
        assert sorted(map(F,re.findall(r'-?\d+\.\d+',block)))==sorted(z)
    for j in range(3):
        a,b,c=[u+v-w for u,v,w in zip(adj,schur(x,min(j,1)),schur(y,j),strict=True)]
        if j==0:a-=F('1e-15')
        if j==2:a+=F('.013366659');c+=1
        assert a>0 and a*c>b*b
    return dict(pivots=[98]*4,small_comparisons=3)


def projected(tex):
    cs,V,U=tb.controls(tex)[:3]
    steps='\n'.join((ROOT/f'GapSumPart{j}.lean').read_text() for j in range(4))
    roots=(ROOT/'GapRenewalSums.lean').read_text()
    cols=[[0]*16 for _ in range(4)]
    for i,(c,vr,ur) in enumerate(zip(cs,V,U,strict=True)):
        p=F(23680632001327476*abs(c[0]-c[1]+c[2]-c[3]),10**30)
        v,u=max(map(abs,vr)),max(map(abs,ur))
        d=max([abs(z) for z in vr[94:]]+[abs(z-w) for z,w in zip(vr,ur)])
        top=[max(F('.55')*u,F('.06102')*p*v),F('.55')*d+F('.02850')*p*u]
        for j,(h,k) in enumerate(zip(r.table(roots,f'upper{i+1}'),r.table(steps,f'steps{i+1}'),strict=True)):
            for t,a in enumerate(top):
                cols[2*t][j]+=a*h/10**39
                cols[2*t+1][j]+=a*F(k,10**12)**16/10**15
    vals=[]
    for i in [0,2]:
        value=sum((1 if j<15 else 92)*(F('.2866')*z*z+33*F('1.04')*F('.121')*w*w)
                  for j,(z,w) in enumerate(zip(cols[i],cols[i+1],strict=True)))
        vals.append(gm.up(10**6*65360000000*value/F('1.04'),11))
    assert vals==['0.06770427053','0.04002914143']
    return vals


def run(tex):
    projection.projection(tex)
    base=r.evaluate(tex)
    ls=base['lower_cuts'][:3]+projected(tex)
    left=list(map(F,ls))
    losses=slices.evaluate(left,slices.rows(tex)[1])
    assert losses['linear_charge']=='128.4417320594'
    assert losses['quadratic_charge']=='8.492635000393'
    table=table20(tex)
    assert input_source(table)==(ROOT/'GapOutwardRows.lean').read_text()
    signed,err=[sum(k) for k in zip(*sum(table,[]))]
    J=(F(signed,10**12)+F(err,10**12)*F('1.00001')+F('1.53')+F('1.25')*gm.tail)/10**6
    assert J<F('.954996331606238')
    v=calculated(tex)
    a,b=F(v['num']),F(v['den'])
    x,y,z=map(F,v['m'][:3])
    un=(F('47.41397767397687')*x+F('63.92829712585109')*y+F('48.67273075863209')*z)/10**6
    old=F('.954996331606238')+un
    assert old<=F('.9553489640107765') and b<=F('.9553489291058854')
    assert a>(1+F('26.01456e-6'))*old and a>(1+F('26.05109e-6'))*b
    assert a-b-F('2e-14')>F('1.013366659')*F('24.559608e-6')
    return dict(source=tb.SOURCE,sha256=tb.SHA,ordinary=gm.up(J,18),matrices=heads(tex),
                low=ls,linear=losses['linear_charge'],quadratic=losses['quadratic_charge'],
                same=gm.lo((a/old-1)*10**6,9),changed=v,endpoint='24.559608',
                inputs='SY limiting measures, grid table, numerical error estimates, progression and trace lemmas. The endpoint requirement assumes eventual absence of gaps through 154.')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('pdf')
    ap.add_argument('--check',action='store_true')
    args=ap.parse_args()
    result=run(tb.read(args.pdf))
    if args.check:
        assert result==json.loads((ROOT/'evidence/gap_closure.json').read_text())
        print('Verified projections, rows, matrices, normalization and endpoint comparison.')
    else:
        print(json.dumps(result,indent=2))
