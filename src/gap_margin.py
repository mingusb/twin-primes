"""Exact arithmetic for the 34-shift score. All analytic inputs are external.

Song & Yue, hexagon:2612.03065, PDF stamped v2, Dec 14 2026.
See the companion note for the insertion estimate. Fractions only. No
numerical upper bound on the weight of actual prime pairs is assumed.
"""
from fractions import Fraction as F
from math import factorial, isqrt
import json

Y, X = F('.2866'), F('.2628609')
d = Y / 3477
raw = '''1.3920799074421e-8 2.35e-22 3.179082236814162e-6 3.70e-22
1.1215416271536e-8 1.99e-22 1.116603051823082e-6 3.81e-22
5.0126413728808e-8 3.98e-22 2.676953845395120e-6 4.32e-22
2.6317547634863e-7 3.85e-22 7.633161720952156e-5 1.30e-21
1.5876768853743e-7 4.85e-22 5.839238654233363e-6 3.70e-22'''
# Table A.19 in units 10^-25 and 10^-45.
mixed = F(20945478303205682154960350-11309368085217533931505150,10**25)
charges = [524553635560360347653960685668698739173800,866357132089025700764052390129343663621150,
591208688473614966086450335295759777397950,913610575416247156660709901566317528586150,
946934714471567598781022498129344580977950,1105223112953368775736669710321022995892500,
811780973433691186834854183610329844886350,828361995538154937095198437528339814189400,
1172720518517964563616013342039693729207650,333645714460401974258232571114409209572050]
base = mixed - F(sum(charges),10**45)
j0 = F('.95500437253125')
def exp_lo(x):
    return sum(x**i/factorial(i) for i in range(36))
def up_root(x):
    s = x*10**48
    return F(isqrt(s.numerator//s.denominator)+1,10**24)
def up(x,n=18):
    a = -((-x*10**n)//1)
    return f"{a//10**n}.{a%10**n:0{n}}"
def lo(x,n=18):
    a = x*10**n//1
    return f"{a//10**n}.{a%10**n:0{n}}"
def mass():
    for i,row in enumerate(raw.splitlines()):
        a,b,c,h = map(F,row.split())
        yield a+b+(c+h+F('1e-10'))/(1 if i<3 else exp_lo(F(1)))
v,u,f,p,q = mass()
assert all(x<=F(y,10**9) for x,y in zip(mass(),[3194,1129,2729,28360,2310]))
log_hi = F('3.526360524617')
assert exp_lo(log_hi)>34
L = 34*Y*log_hi/33
A = 34*F('.028487899')
G = 34*(F('.061007317')-d)
linear = 2*(up_root(34*v*p)+up_root(34*u*q))
quadratic = L*f+A*u+G*v
correction = F('47.41397767397687')*v+F('63.92829712585109')*u+F('48.67273075863209')*f
trunc = F('.000000417')*F('.266')+45*F('.0000000646')+F('.00012564')/44
den = j0+correction
num = base-linear-quadratic-trunc
finite = sum(map(F,('17.740','.859','.2725','12.865','.123','.2071')))
tail = sum(map(F,('.001','.110','.510','1.43','.031','.000025')))
j_trial = (F('954960.135') + F('1.00001')*finite + F('1.53') + F('1.25')*tail)/10**6
assert j_trial <= F('.954996334451916')
assert 10**6*num > 1000010*den+F('.292')*den
assert num>F('1.000018706')*(j_trial+correction)
def ppm(n,d):
    return lo((n/d-1)*10**6,9)
def output():
    n0,d0 = F('.9553671275858655'), F('.95536081653125')
    n1=base-F('.000142361')-F('.000005874')
    return {'unit':'parts per million above one prime per translate, lower endpoints',
            'published_ratio':ppm(n0,d0),'retain_integral_precision':ppm(n1,d0),
            'tighten_mask_and_insertion':ppm(num,den),
            'sensitivity_only':{'assumption':'1.00001 inflation valid for the six finite errors',
                'ordinary_base_upper':up(j_trial),
                'score_if_valid':ppm(num,j_trial+correction)},
            'mass_upper':[up(t,22) for t in mass()],
            'unrestricted_lower':lo(base,22),'linear_upper':up(linear,22),
            'difference_coefficient_upper':up(L),'inner_upper':up(A),'outer_upper':up(G),
            'quadratic_upper':up(quadratic,22),'truncation_upper':up(trunc,22),
            'ordinary_correction_upper':up(correction,22),
            'numerator_lower':lo(num,22),'denominator_upper':up(den,22)}
if __name__=='__main__':
    print(json.dumps(output(),indent=2))
