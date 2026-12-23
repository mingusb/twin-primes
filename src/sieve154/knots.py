"""Extract the simultaneous knot tests from Song and Yue A.3 and A.6.

The right-hand limit at X occurs separately from the value at X.
All checks are rational. The analytical premises are in the proof guide.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json
import slices

gm, tb = slices.gm, slices.pj.tb
ROOT = Path(__file__).resolve().parents[1]

HEADER = """import GapKnots

/-! SY, Tables A.3 and A.6. Reproduce with sieve154/knots.py. -/
namespace PrimeWindows.Gap.Knots

set_option maxHeartbeats 6000000
set_option maxRecDepth 12288
"""
def extract(text):
    c,V,U = tb.controls(text)[:3]
    out, info, names = [HEADER], [], []
    for i,(C,Vr,Ur) in enumerate(zip(c,V,U,strict=True),1):
        v,u = max(map(abs,Vr)),max(map(abs,Ur))
        z = list(zip(Vr[:95],Ur,strict=True)) + [(x,0) for x in Vr[94:]]
        assert len(z)==107 and z[94][0]==z[95][0]
        p = F(23680632001327476 * abs(C[0]-C[1]+C[2]-C[3]),10**30)
        d = max(abs(a-b) for a,b in z)
        j = max(abs(a-b) for a,b in z[78:])
        assert 10**6*j <= 862783*v+469761*u
        pv = max(F('.55')*u,F('.06102')*p*v)/(F('.55')*u+F('1.84')*v)
        pu = (F('.55')*d+F('.0285')*p*u)/(F('.55')*v+F('1.41')*u)
        assert pv <= F('.714563') and pu <= F('.733056')
        names.append(f'row{i}')
        info.append(dict(row=i, V=gm.up(pv,9), U=gm.up(pu,9), p0=gm.up(p,10)))
        out.append(f'def row{i} : Line := ⟨{v},{u},{d},')
        out.append('  '+','.join(map(str,C))+', [')
        data = [f'({a},{b})' for a,b in z]
        out.append(',\n'.join('    '+','.join(data[k:k+2]) for k in range(0,len(data),2))+']⟩')
        out.extend(['',f'theorem row{i}_ok : check row{i} = true := by decide +kernel',''])
    out.append('def lines : List Line := ['+','.join(names)+']')
    out.append('theorem all_ok : lines.all check = true := by')
    out.append('  simp only [lines, List.all_cons, List.all_nil,')
    out.append('    '+', '.join(x+'_ok' for x in names[:6])+',')
    out.append('    '+', '.join(x+'_ok' for x in names[6:])+', Bool.and_true]')
    out.extend(['','#print axioms all_ok','end PrimeWindows.Gap.Knots',''])
    return '\n'.join(out),info


def calculate(text, write=False):
    source, rows = extract(text)
    file=ROOT/'GapKnotTable.lean'
    if write:
        file.write_text(source)
    assert file.read_text()==source
    l,r=slices.rows(text)
    f=F('.862783')*gm.up_root(l[0])+F('.469761')*gm.up_root(l[1])
    l[2]=F(gm.up(f*f,11))
    l[3]=F(gm.up(l[3]*F('.714563')**2,11))
    l[4]=F(gm.up(l[4]*F('.733056')**2,11))
    out=slices.evaluate(l,r)
    assert F(out['score_margin']) > F('14.52609')
    assert F(out['mass_margin']) > F('13.69423')
    return dict(source=tb.SOURCE,sha256=tb.SHA, ratios=rows, cases=13*107,
                lower_cuts=[gm.up(x,11) for x in l], prices=out,
                caveat='Requires the common moment estimates. No new bound on paid consecutive pairs.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('pdf')
    p.add_argument('--write',action='store_true',help='Regenerate the Lean table')
    a=p.parse_args()
    print(json.dumps(calculate(tb.read(a.pdf),a.write),indent=2))
