"""Recreate both rows of appendix L using rational interval endpoints.

Use --fresh to recompute both multivariate corrections and the product
coefficient. With no option, use the saved rational bounds for the two
corrections and check every other numerical component. Neither mode
establishes a distribution theorem.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse, json, contextlib, sys
import lines, patterns, simplex

DATA=Path(__file__).with_name('coefficients.json')
def run(fresh=False):
    data=json.loads(DATA.read_text())
    if fresh:
        import pieces,verify
        with contextlib.redirect_stdout(sys.stderr):
            verify.main()
            for key,method in [('loss',pieces.loss),('saving',pieces.saving)]:
                new=method(*data[key]['parameters'])
                assert new==list(map(Q,data[key]['bounds']))
    terms={}
    for key in ('loss','saving'):
        assert data[key]['parameters']==[12313,16300]
        terms[key]=sum(x*Q(y) for x,y in zip((4,1,3,1,1,1),data[key]['bounds'],strict=True))
    assert terms['loss']<Q('0.138832789')
    assert terms['saving']>Q('0.050658547')
    out={'description':'Arithmetic conditional on the stated analytic estimates',
         'common_cost_upper':'0.138832789','common_gain_lower':'0.050658547',
         'switch_factor_upper':'3.246034','calculations':[]}
    for d,e,l,s,v,z in [
        (24589,27500,'15.275431125','15.363605368','0.188897323','3.195355'),
        (26096,27434,'15.212210555','15.300384798','0.199605018','3.189662')]:
        caps=(12313,16300,20000,d,e,100000)
        values=lines.main(caps[0],caps[1],d,e)
        line=sum(x*y for x,y in zip(values,(4,1,3,2,1,1,1,1),strict=True))
        assert line<Q(l)
        assert Q(l)+Q(out['common_cost_upper'])-Q(out['common_gain_lower'])+Q(1,10**10)<Q(s)
        total=0
        profiles=[]
        for code in patterns.gen(caps):
            amount=patterns.loss(code)
            if not amount:
                continue
            assert 4<=len(code)<=6 and code[0]<4
            low,high=simplex.slab(code,caps)
            assert low<=high
            total+=high*amount
            profiles.append(dict(bands=patterns.name(code),correction=amount,
                                 volume_lower=low,volume_upper=high))
        assert total==simplex.integral(caps)[1]
        assert Q(total,simplex.W)<Q(v)
        cap=(Q(s)+Q(out['switch_factor_upper'])*Q(v))/5
        assert cap<Q(z)
        out['calculations'].append(dict(cuts=caps,cut_denominator=100000,
            line_upper_units_1e12=[lines.up(x) for x in values],line_sum_upper=l,
            signed_upper=s,volume_upper=v,candidate=z,volume_units=simplex.W,
            positive_volume_patterns=sum(p['volume_upper']>0 for p in profiles),
            patterns=profiles))
    return out

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    p=argparse.ArgumentParser()
    p.add_argument('--fresh',action='store_true')
    print(json.dumps(run(p.parse_args().fresh),indent=2))
