"""Recompute consequences and check coverage of every row of page one.

A changed number in the paper is never by itself an input to a proof.
Rebuild the corresponding Lean certificate before promoting an estimate.
The experimental prices and the limiting prices live in separate ledgers.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import re
import sys

import extract
import friable
import spectrum
import mesh
import right_blocks

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(1, str(ROOT))
import slices

M = 10**6
load = lambda key: json.loads((ROOT / 'evidence' / (key + '.json')).read_text())
source = lambda name: (ROOT / (name+'.lean')).read_text()
gm = slices.gm


def brun():
    # The width is interval arithmetic on exact endpoints, not the sum itself.
    def constants(name):
        return {n: F(int(num),10**int(e)) for n,num,e in re.findall(
            r'def (\w+) : ℝ := (\d+) / 10\^(\d+)',source(name))}
    c = constants('BrunWidth')
    lo, hi = c['left19'], c['right19']
    width = hi-lo
    old = c['oldRight']-c['oldLeft']
    cut = int(re.search(r'finiteRemainder ≤ \((\d+):ℝ\)/10\^30',source('brun/FineResult'))[1])
    remainder = F(cut,10**30)
    tail = F('.2294688980') + F('.0049837787')
    total = remainder + tail
    return dict(left_endpoint=gm.lo(lo,30),right_endpoint=gm.up(hi,30),
                width=gm.up(width,30),width_ratio=gm.lo(old/width,5),
                overlap_subtracted=gm.lo(hi-remainder,30),
                complete_with_external_tail=gm.up(total,10),
                common_constant_width_cancelled=gm.lo(2*(total-lo),15),
                gain_in_gap_cost_from_constant_alone=0)


def profile(terms):
    x,y = map(lambda z:list(map(F,z)),terms)
    proposed = slices.evaluate(x,y)
    # Use outward rounding before the transfer just as in the formal proof.
    debit = sum((a+b)*t for a,b,t in zip(x,y,map(F,('47.41397767397687',
                   '63.92829712585109','48.67273075863209'))))
    w = F('.955004324912873') + debit/M
    p = F('.95551662473790042') - gm.trunc - (
        F(proposed['linear_charge']) + F(proposed['quadratic_charge']))/M
    return dict(original=dict(score_margin=gm.ppm(p,w),
                mass_margin=gm.lo((p-w-F('2e-14'))*M/F('1.013365524'),9)),
                modified=proposed)


def changes():
    split, knots = load('gap_slices'),load('gap_knots')
    assert split['sha256']==knots['sha256']
    cases={'split':split['low'],'knots':knots['lower_cuts']}
    if (ROOT/'evidence/gap_renewal.json').exists():
        proof=load('gap_renewal')
        assert proof['sha256']==knots['sha256']
        cases['renewal']=proof['lower_cuts']
    best=cases['split']
    results={}
    trace=F(load('gap_mesh')['separate_trace_test']['floor_per_million'])
    for name,z in cases.items():
        assert len(z)==len(best)==5
        # Same five quantities, same profiles, same exclusions.
        best=[min(a,b,key=F) for a,b in zip(best,z)]
        out=profile((best,split['grid']))
        saved=out['modified']
        if name=='knots':
            assert saved==knots['prices']
        if name=='renewal':
            assert saved==proof['prices']
        out['new_weight_gain_millionths']=gm.lo(
            F(saved['mass_margin'])-F(out['original']['mass_margin']),7)
        out['minimum_cost_multiple']=gm.lo(trace/F(saved['mass_margin']),3)
        results[name]=out
    closed=load('gap_closure')
    assert closed['sha256']==knots['sha256']
    now=[min(a,b,key=F) for a,b in zip(best,closed['low'],strict=True)]
    ls,grid=map(lambda a:list(map(F,a)),(now,split['grid']))
    env=slices.evaluate(ls,grid)
    p=F('.95551662473790042')-gm.trunc-(F(env['linear_charge'])+F(env['quadratic_charge']))/M
    w0=F(closed['ordinary'])
    v,u,f=[a+b for a,b in zip(ls[:3],grid[:3],strict=True)]
    costs=(
      ('original',F(0),['47.41397767397687','63.92829712585109','48.67273075863209'],'1.013365524'),
      ('modified',F(closed['changed']['whole']),['47.59617999181606','63.44979442260716','48.13423724703166'],'1.013366659'))
    out={}
    for key,whole,coef,price in costs:
        a,b,c=map(F,coef)
        d=w0+whole+(a*v+b*u+c*f)/M
        out[key]=dict(score_margin=gm.ppm(p,d),
            mass_margin=gm.lo((p-d-F('2e-14'))*M/F(price),9))
    assert F(out['original']['score_margin'])>F('26.01456')
    assert F(out['modified']['score_margin'])>F('26.05109')
    assert F(out['modified']['mass_margin'])>F('24.559608')
    out['loss_share']=gm.up(1-F('26.01456e-6')/F('.815157'),9)
    out['minimum_cost_multiple']=gm.lo(trace/F(out['modified']['mass_margin']),3)
    results['omitted_coordinate']=out
    return results


def exceptions():
    # Three deletions from Ju's T37, normalized to start at zero.
    raw=source('GapSmoothTriangle')
    marks=[json.loads(s) for s in re.findall(
        r'def choice\d+ : Finset ℕ :=\s*(\[[\d,]+\]).toFinset',raw)]
    permitted=[(372,930),(372,1860),(930,1860)]
    deletions=[[0,1944,3600],[1320,1350,1944],[1728,1872,1944]]
    tests=[]
    for h,r,j in zip(marks,deletions,permitted,strict=True):
        pattern=[v for v in friable.T37 if v not in r]
        assert [v-pattern[0] for v in pattern]==h
        _,diff=friable.verify(h,31)
        exc=[x for x in diff if x%31==0]
        assert len(exc)==4 and all(exc.count(d)==2 for d in j)
        assert len(diff)==561 and 156 not in diff
        tests.append(tuple(sorted(set(x for x in diff if x>=156))))
    return tests


def selection():
    # The selection bound is a universal theorem. Numeric transfer uses
    # the same fixed cutoff as the residue test, without rescaling x.
    single,best=extract.search(34)
    P=extract.primes(34)
    thresholds=[best(P[i:])[0] for i in range(3)]
    assert source("GapExtract34")==extract.article(34,verbose=False)
    den=[n-1 for n in thresholds]
    old=[295,148,99]
    prior=[n-1 for n in old]
    assert den==[180,90,60]
    h=source("GapSixWidth")
    S=json.loads(re.search(r'def sixPattern.*?:=\s*(\[.*?\])\.toFinset',h,re.S)[1])
    assert len(set(S))==len(S)==34 and min(S)==0
    assert all(len({6*i%p for i in S})<p for p in P)
    width=6*max(S)
    assert width==324 and 'narrowSix' in h
    return dict(selection=thresholds,greedy=[single(P[i:]) for i in range(3)],
                comparison=old,source='Ahmad, 2612.03963v1, Theorems 1–3',
                denominators=den,former_denominators=prior,
                threshold=M,guaranteed=M//den[0],former=M//prior[0],
                six_width=width,former_width=510,scale_six=S,
                premise='For recurrent ordinary differences use DHL 34. For a long preceding gap use LocalScores.')


def class_sums(m, base):
    # Same p in two calculations on disjoint sets of pairs.
    first=spectrum.read_proofs()[0]
    p=73
    prefix=len(spectrum.minimum([r for r in first if max(r)<=186]))-1
    blocks=(M-186)//156
    folded=prefix+blocks*(p-34)
    fixed=mesh.starts(m,mesh.PRIMES[6:])
    extra=mesh.starts(m,(*mesh.PRIMES[6:],p))
    assert all(p-len({a%p for a in h})==41 for h in m.values())
    assert extra['classes']==41*fixed['classes']
    result=extra['classes']+folded
    same=fixed['classes']+folded
    assert (prefix,blocks,same,result)==(4,6409,251791,325231)
    sel=selection()
    reserve=sel['guaranteed']
    assert (reserve,result-1+reserve,folded+reserve)==(5555,330785,255510)
    return dict(isolation=sel,total_prime_exclusions=result-1+reserve,
                total_prime_to_near_cap=folded+reserve,first_non_156=prefix,width=156,blocks=blocks,prime=p,
                minimum_endings=p-34,required_longer_starts=folded,
                joint_classes=extra,reference=base,fixed_modulus_starts=same,
                fixed_modulus_price_units_saved=same-base,
                larger_modulus_starts=result,other_starts_if_one_class=result-1,
                applies='One common late interval, progression estimate, no recurring gap through 154.')


def joint():
    records=list(spectrum.read_proofs()[0])
    info=friable.evidence()
    tests=[tuple(z['if_no_154']) for z in info['rows']]
    assert len(records)==24
    before=spectrum.minimum(records)
    after=spectrum.minimum([*records,*tests])
    new=exceptions()
    final=spectrum.minimum([*records,*tests,*new])
    assert len(final)==len(after) and any(set(after).isdisjoint(r) for r in new)
    m=mesh.roster()
    tables=[mesh.starts(m, p) for p in [(), (73,), mesh.PRIMES[6:]]]
    prior=mesh.counts(M,tables)
    worst=max(z['classes'] for z in tables)
    # These spectra cannot be summed with the disjoint block count.
    counts=max(prior['sizes'],len(after))
    assert len(after)==len(before)==6 and counts+worst-1==16121
    old=class_sums(m,counts+worst-1)
    batched=right_blocks.receipt(old)
    return dict(original=len(records),added=len(tests),old_witness=before,
                with_patterns=after,new_alone=spectrum.minimum(tests),
                extra_triangle_tests=len(new),all_tests=final,
                joined_counts=old, simultaneous_blocks=batched,
                priced_intervals=prior,excluded_from_one_class=counts+worst-2,
                lower_count_gain=len(after)-len(before),
                conditions='LocalScores and no arbitrarily late gap through 154')


def instruments():
    ratios=[]
    for v in load('gap_joint')['bands']:
        caps=v['tests']['bases_2_3']['caps']
        def cost(*keys):
            return min(caps[k]['upper'] for k in keys)
        a=cost('interior_only')
        b=cost('interior_only','brun_reserve','twin_reserve')
        c=cost('interior_only','brun_reserve','twin_reserve','matched_counts','counts_brun','counts_twins')
        assert c>=v['actual_cost']-1e-5
        ratios.append(dict(x=v['x'],initial=round(a,6),saving_from_reserves=round(a-b,6),
                           saving_from_measured_counts=round(b-c,6),final=round(c,6)))
    return dict(experimental_ppm=ratios,
                dyadic_coefficient_ratio=str(F(26,4)/F(5,16)),
                finite_price_ratio=int(F(6,2**42)/F(4,5*2**64)),
                finite_range='2^4095 <= N and N+154 <= 2^4097',
                assumption='The observed count in a finite band is not a limiting bound.')


def integral():
    """Recompute the exact polynomial certificate, independent of Lean's arithmetic."""
    pieces=[]
    for name,a,b,l,u in [('Left','0.5','0.5','0.24589','0.25'),
                          ('Right','1','2.5','0.25','0.264')]:
        a,b,l,u=map(F,(a,b,l,u))
        m=source('Sieve'+name)
        terms=re.search(r'Poly : List ℝ :=\s*\[([\d,\s/]+)\]',m)[1]
        co=[F(x.strip()) for x in terms.split(',')]
        assert co[0]==0 and len(co)>=8
        for j in range(1,len(co)):
            d=F(2,j) if j in (1,3,5,7) else F(0)
            assert (a-F('.326'))*co[j]==a*co[j-1]+d
        assert min(co)>=0
        def P(t):
            z=1-F('.326')/(a-b*t)
            assert 0<=z<1
            return sum(c*z**(j+1)/(j+1) for j,c in enumerate(co))
        h=F(re.search(r'Primitive :\s*([0-9.]+) < prim',m)[1])
        assert P(l)-P(u)>h
        pieces.append(dict(degree=len(co)-1,lower=str(h),section=name))
    v=sum(F(i['lower']) for i in pieces)
    assert v==F('.0384326128')
    t=F(1,5)/F('1.781072415')*(F('27.4829')+F('.016609302')+
        F('5.81637')*F('.195422655864'))-F(2,5)*(F('.02495757')+v+F('.008069424'))+F(1,10**10)
    assert t<F('3.1870248585')
    assert F('3.187026454')-F('3.1870248585')==F('0.0000015955')
    return dict(segments=pieces,lower=str(v),saving_over_rectangles=str(F(2,5)*(v-F('.038429937'))),
                price_upper_rational=str(t),ceiling='3.1870248585',first_multiple=10,
                hypotheses='Ibarra, proof of Theorem D with the integral in (10.1) left unrounded.',
                application='Updates the twin-count cap. Zero remains compatible with it.')


def price_changes():
    """Integrate the two exact polynomials of MarkLog and MarkArea."""
    g,p = [F(0)],[F(1),F(0)]
    for j in range(1,14):
        g.append((F((-1)**(j+1),j)-g[-1])/2)
        p.append(g[-1]/(j+1))
    q=[]
    for j in range(17):
        q.append((24*(p[j] if j<len(p) else F(0))-
                  (6*q[-1] if j else 0)+(q[-2] if j>=2 else 0))/27)
    assert g[-1]>0 and q[-1]>0>q[-2]
    for series,module,name in ((g,'MarkLog','coefficients'),(q,'MarkArea','poly')):
        data=re.search(r'def '+name+r' : List ℝ :=\s*\[([^\]]+)\]',source(module))[1]
        assert [F(x.strip()) for x in data.split(',')]==series
    upper=sum(c*F(3,7)**(i+1)/(i+1) for i,c in enumerate(q))
    assert upper < F('.36914473569')
    def logcap(r,b):
        a=F(b)
        term=total=F(1)
        for k in range(1,17):
            term*=a/k
            total+=term
        assert a>0 and total>r
        return a
    shoulder=F('.903495852')
    logcap(F(50,39),shoulder*F(11,40))
    discount=F('1.280735')-upper-shoulder
    assert discount>F('.00809441231')
    mass=F(8337051620707+5349821530481+2*859881176117,10**15)
    limit=(F('9.071562649')-F('3.964504662')+mass+discount)/4
    pool=F('1.2826397587')
    assert pool<limit and pool-F(1025631853304867,8*10**14)>F('.000599942')
    k=F(3929839217556685433665497,2**80)
    bounds={}
    for a,ell,c in [('0.75','.287682073','0.347475438'),
                    ('0.6744','.393931872295','0.00209061691'),
                    ('0.673966413','.394575001656','0.00000000478')]:
        assert pool-k*logcap(1/F(a),ell)>F(c)
        bounds[a]=c
    assert F(bounds['0.6744'])>41*F(61483810070100487491,2**80)
    return dict(earlier_rows='1.280735',upper_first=str(upper),upper_last=str(shoulder),
                exact_lower_discount=str(discount),projected_lower_limit=str(limit),
                full='1.2826397587',supply=bounds,
                analytic_inputs=['Ibarra sec. 7 unaffected rows and disjoint corrections',
                                 'marked level and linear sieve BA-BI',
                                 'Wei strip at the stated ratio'])


def overlap():
    """Only disjoint expenses enter together. Check the combined inequalities."""
    m=source('RegionData')
    def entries(keys,where):
        parts=[int(re.search('theorem '+key+'_cost : '+key+r' = (\d+)',m)[1]) for key in keys]
        n=int(re.search('theorem '+where+'_sum : '+where+r' = (\d+)',m)[1])
        assert n==sum(parts)
        return F(n,10**14)
    J=entries(('firstMiddle','firstLast','secondMiddle','secondLast'),'layer')
    C=entries(('threeSmall','fourSmall'),'removed')
    K=F(3929839217556685433665497,2**80)
    triples=F('3.964504662')/F('3.26566')
    assert 2/F('.615255')<K
    full=(F('9.071562649')+F('.00809441231')+C-K*triples+J)/4
    rectangles=F('.0175')/F('.008639')*(F('.264')-F('.24589'))*(F('.163')-F('.12313'))
    assert rectangles>F('.00146264611')
    upper=(F('27.4829')+F('.016609302'))/(5*F('1.781072415'))+K*F('.195422655864')/5
    upper-=F(2,5)*(F('.02495757')+F(integral()['lower'])+F('.008069424')+rectangles)
    upper+=F(1,10**10)
    cap,pool,floor=re.search(r'⟨([\d.]+),([\d.]+),([\d.]+),K,upper t',source('RegionTransfer')).groups()
    assert upper<F(cap) and F(pool)<full
    D0=F(1025631853304867,800000000000000)
    K0=F(978169319132776792411137961382982757,302231454903657293676544000000000000)
    def ref(z):
        return D0-K0*sum(2/(v**i*i) for v in z for i in (1,3,5,7))
    assert ref([F(15),F(13)])<F('.350959440')
    assert ref([F(19),F(17),F(19),F(581,19)])<F('.007082942')
    results={}
    for b,y,L in [('0.75','.287682073',floor),('0.6744','.393931872295','.007616538'),
                  ('0.672822','.396274471691','.000001481')]:
        h=F(1)
        e=h
        for i in range(1,16):
            h*=F(y)/i
            e+=h
        assert F(b)*e>1 and F(pool)-K*F(y)>F(L)
        results[b]=L
    assert F(cap)+F('.00001')>=9*F(floor)
    assert 10*F(floor)*F(1024,1025)**2-F(cap)-F('.00001')>F('.33726')
    return dict(K=str(K),multiplicity_credit=str(C),triple_credit=str(J),
                extra_pair_credit=str(rectangles),full=pool,ceiling=cap,
                full_rational=str(full),ceiling_rational=str(upper),supply=results,
                assumptions=['Ibarra unaffected rows, Li (48) before integration',
                             'Wei density and Pascadi distribution extended in BT',
                             'Common mark estimate, twofold rectangle, listed mass inputs'],
                propagation='Improves the rejection allowance. Does not price the endpoint square at distance 156.')


def rates():
    # Coefficients displayed in page-three inequality. No unsupported
    # distribution estimate is imported as a verified count.
    q=source('SieveReprice')
    a,b,c,k=re.search(r'⟨([\d.]+),([\d.]+),([\d.]+),([\d.]+),ceiling h.signed',q).groups()
    current=overlap()
    stages=[]
    for status,pool,floor,upper,price in [
            ('cited','1.2806','.345435','3.18703','3.250687'),
            ('retained digits','1.28061615562','.345451835','3.187025929','3929839217556685433665497/1208925819614629174706176'),
            ('integrated','1.28061615562','.345451835',integral()['ceiling'],'3929839217556685433665497/1208925819614629174706176'),
            ('marked',price_changes()['full'],price_changes()['supply']['0.75'],integral()['ceiling'],'3929839217556685433665497/1208925819614629174706176'),
            ('joint',current['full'],current['supply']['0.75'],current['ceiling'],current['K']),
            ('unused alternative',b,c,a,k)]:
        # Compare the leading terms in the limit. The finite threshold
        # still needs control of log(x), the rounding and the error.
        v=(F(upper)+F('0.00001'))/F(floor)
        stages.append(dict(status=status,all_candidates=pool,exclusion_price=price,
                           kept=floor,ceiling=upper,first_multiple=1+int(v)))
    return stages


def marked(t=F(2,7),eps=F(1,140)):
    """Exact Appendix BG comparison. No numerical sieve savings inferred."""
    t,eps=F(t),F(eps)
    assert 0 < eps and F(2,7) <= t <= F(3,10)-eps
    theta=1-3*t/2-eps
    u=theta-t
    eta=eps/1000
    old=F(11,20)
    # The residual weight must be shared across marks.
    slacks=(1-(2*u+t+eta),2-(2*u+5*t+eta),
            2*(1-11*eta)-(4*u+3*t),2*(1-11*eta)-(3*u+4*t))
    assert min(slacks) >= eps and u >= F(1,4)+3*eps/2
    assert eps/2 <= theta-old == F(3,2)*(F(3,10)-t)-eps <= F(3,140)-eps
    return dict(mark=str(t),old_level=str(old),level=str(theta),gain=str(theta-old),
                old_residual=str(old-t),residual=str(u),epsilon=str(eps),
                slacks=[str(q) for q in slacks],attribution='Zhu Lemma 6.1, independent derivation BA-BF',
                scope='All odd marks, absolute sum after one common residual average',
                use='The exponent feeds compatible marked rows only. No two-endpoint weight price follows.')


def isolated_endpoints():
    """Keep the same certified threshold on the restricted set.
    All cutoffs are asymptotic. No claim that a numerical x fits.
    """
    def constant(module,name):
        return F(re.search(r'^def '+re.escape(name)+r' : ℝ := (\d+\.\d+)$',
                           source(module),re.M)[1])
    c=lambda name: constant('GapScoreClosure',name)
    budget=c('newMass')
    error=constant('GapBarePrices','ε')
    tol=constant('GapOutside','tol')
    fee=constant('GapBorder','price')
    unrounded=(c('floorP')-c('capNew')-2*error)/fee
    kept=unrounded-6*tol
    assert kept>budget
    assert '157+R' in source('GapFlankJoint') and '≤ 136 *' in source('GapFlankMean')
    assert '2*(L:ℝ)*wall' in source('GapGuardWindow')
    assert '1632*multiplier D K + 16' in source('GapGuardWidth')
    assert 'Star Follows 181' in source('GapFrequentRows')
    return dict(per_loss=str(tol),lower_before=str(unrounded),lower_after=str(kept),
                margin_after_six_losses=str(kept-budget),
                allowance_millionths=gm.lo(M*budget,6),
                subset='consecutive endpoints, all 34 marks rough, flanking gaps > R',
                maximum_starts='1 + floor((x-1)/(157+R)) when R >= 156',
                same_class='also 2*(1+floor((x-1)/Q))*prod(1-1/p)^34 + 4*M^4 for 156<p<=Z and M>=Z^280',
                recurrence='arbitrarily large intervals, constants depend on the pattern',
                coverage={'list':181,'through_million':1000000//180,'six_dilation':6*54},
                missing='upper estimate on that same restricted square')


def row_index():
    # Each group records where the displayed inputs enter. Terminal rows
    # (e.g. a barrier) are not numerical prices.
    groups=[
      (5,'reciprocal sums / counts','BrunWidth brun/FineResult BrunExchange TailCancel GapPaperInputs'),
      (1,'tuple input','Gap156'),
      (4,'frequent large preceding gaps','GapFrequent GapFrequentRows GapFlankTransfer GapGuardWidth GapOmit GapSelect GapExtract34 GapDelta GapScale GapPreceded GapSixWidth'),
      (5,'smooth differences','GapFrequentRows GapSmoothPairs GapFriable31 GapFriable47 GapFortyOne GapClaims GapSieveLoop'),
      (1,'residue obstruction','GapResidueLimit GapSmoothTriangle GapTrianglePrice'),
      (4,'gap sizes and residues','GapSix GapAllClasses GapBlockCount GapTag73 GapAssembly GapEndAssembly GapCostTransfer GapBandPrice'),
      (4,'start labels and isolated predecessors','GapRightPrior GapMissing GapBlockLabels GapArray GapBlockRoster GapFreeRows GapIndexCost GapIndexSieve GapRightTickets GapOccupied GapCharging GapMatched GapEndAssembly GapIsolation GapRightFlow'),
      (1,'original matrix','GapOriginalLedger GapRenewalBudget GapOutwardRows GapOutward GapTiltColumns GapOmitted GapScoreClosure GapResolved'),
      (4,'shifted score and endpoint mass','GapOutside GapMeanFee GapFlankMean GapGuard GapGuardSquare GapGuardMass GapGuardSite GapGuardEuler GapGuardWindow GapFlankTransfer GapGuardWidth GapFrequent GapFrequentRows GapFlankJoint GapKnotTarget GapLowTransfer GapRenewalBudget GapBandPrice GapSchur GapBorder GapScoreClosure GapResolved GapRetainedLoss GapScoreInputs'),
      (1,'obstruction for one comparison','GapTraceCost'),
      (1,'marked progressions','ShiftWidths ShiftSplit ShiftIdentity ShiftMask ShiftRough ShiftTrim ShiftSlack ShiftMarks'),
      (5,'population and cutoffs','MarkLog MarkArea MarkVariables MarkTransfer MarkSquarefree MarkSupply RegionCheck RegionData RegionSupport RegionTransfer RegionCompare PairBand PairIntegral SieveUnrounded SieveGamma SieveLog SieveArea SieveLeft SieveRight SieveSavings FirstMultiplier GapTablePass GapSieveLoop'),
      (1,'restricted products','PartnerPower PartnerQuarter ProductTests'),
      (1,'terminal conjecture','TwinClosure'),
      (2,'uniform errors','WideReal GapPaperInputs'),
      (1,'obstruction for unrestricted errors','CarmichaelGate'),
      (2,'test menus','PartnerQuarter PartnerDense ProductTests'),
      (2,'finite errors','GapPacked GapTransfer64 GapPaperInputs')]
    tex=(ROOT/'note/TwinPrimeSieve.tex').read_text()
    # E = independently cited benchmark. I = an intermediate calculation.
    # Keep the proof inventory in mathematical (not typographic) order.
    rows = {}
    tag = re.compile(r'^\\rid\{([EI]\d+)\}$')
    for line in tex.splitlines():
        if not line.startswith(r'\rid{'):
            continue
        fields=line.split(' & ')
        name=tag.fullmatch(fields[0])[1]
        assert name not in rows and len(fields)==(7 if name.startswith('E') else 6)
        key=re.search(r'\\go\{([\w/]+)\}',fields[3])[1]
        assert source(key),key
        links=re.findall(r'\\(toid|fromid|ifid|sameid|linkrow)\{([EI]\d+)\}',fields[5])
        assert links,name
        edges=[]
        for kind,dest in links:
            if kind!='linkrow':
                last={'toid':'feeds','fromid':'uses','ifid':'conditional','sameid':'shares'}[kind]
            edges.append([last,dest])
        rows[name]=dict(id=name,label=fields[1],result=fields[3],
                        proof=key,links=edges)
    def span(k,i,j):
        return [k+str(a) for a in range(i,j+1)]
    order=(span('E',1,15)+span('I',1,9)+span('E',16,18)+span('I',10,12)
           +span('E',19,23)+['I14']+span('E',24,28)+span('I',15,18)+['I13','I19','I20','I21'])
    groups.append((1,'one class after sieving the marked positions',
                   'GapGuardClear GapMarkedJoint GapFlankJoint'))
    groups.extend([
      (1,'repeated occupancy','GapLabelSlices GapLabelCopies GapLabelRate GapLabelTotal GapLabelFlow GapLabelJoint'),
      (1,'small-prime wheel','GapResidueCap GapWheel34 GapWheelPrice GapWheelJoint'),
      (1,'combined smooth price','GapSmoothBill GapSlotLimit GapWheelJoint GapLabelFlow')])
    assert len(rows)==len(order)==len(set(order)) and set(order)==set(rows)
    out=[]
    for size,stage,modules in groups:
        for m in modules.split():assert source(m),m
        for key in order[len(out):len(out)+size]:
            row=rows[key]
            assert all(v in rows and v!=key for _,v in row['links'])
            out.append(dict(**row,calculation=stage,
                            modules=list(dict.fromkeys([row['proof'],*modules.split()]))))
    assert len(rows)==sum(g[0] for g in groups)==len(out)
    for value in ('26.05109','26.01456','24.559608','999968087','249{,}951','325{,}231','591{,}463{,}116','591{,}387{,}840','1{,}182{,}850{,}955','75{,}276','5{,}555','330{,}785','324a','181$ integers','3.1858547324','1.2881656798','0.353001359','007616538','1{,}080'):
        assert value in tex,value
    return sorted(out,key=lambda row:(row['id'][0],int(row['id'][1:])))


def report():
    return dict(coverage=row_index(), isolated=isolated_endpoints(), reciprocal=brun(),pattern_test=joint(),
                scores=changes(),prices=instruments(),marked=marked(),changed_rows=price_changes(),sieve=rates(),joint_update=overlap(),integrated_saving=integral(),
                conclusion='An upper price for the same square meeting the gap criterion in GapMissing, or proof of a missing required label arbitrarily far out, would suffice. Neither is established.')


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    r=report()
    if args.check:
        assert json.loads(json.dumps(r))==load('page_one')
        print('Verified',len(r['coverage']),'displayed rows and recomputed the shared calculations.')
    else:
        print(json.dumps(r,indent=2))
