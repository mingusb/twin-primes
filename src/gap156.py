"""Song and Yue, Hexagon 2612.03065v1, 3.1115–3.1118.
Import the final enclosures and exercise the same prime detector on 34 shifts.
All rational and finite checks here concern the stated data only.
"""
from itertools import combinations
from fractions import Fraction as Q
import json
from gap_admissibility import witness, admissible, primes_up_to
from weighted_swap import detect, evaluate

H34 = (0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,
       104,110,116,122,126,132,140,144,146,150,152,156)
SOURCE = "https://hexagonmath.org/pdf/2612.03065v1#page=249"


def inspect():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    assert len(set(H34)) == 34 and admissible(H34)
    assert all(all(h%p != r for h in H34) for p,r in zip(
        (2,3,5,7,11,13,17,19,23,29,31),(1,1,3,1,4,8,1,3,13,18,5),strict=True))
    assert [(a,b) for a,b in combinations(H34,2) if b-a>154] == [(0,156)]
    assert witness(156,34)[0] is not None
    shorter, stats = witness(154,34)
    assert shorter is None
    h33 = witness(152,33)[0]
    assert admissible(h33) and not witness(150,33)[0]
    a = Q('0.9553671275858655')
    b = Q('0.95536081653125')
    m = a/b
    assert Q('1.000006605') < m < Q('1.000006606')
    assert Q(1)-(m-1)/Q('0.8152') < Q('0.9999919')
    t = m-1
    dist = {(h,): m/34-(t if h in (0,156) else 0) for h in H34}
    dist[0,156] = t
    assert min(dist.values()) >= 0 and sum(dist.values()) == 1
    assert all(sum(w for s,w in dist.items() if h in s) == m/34 for h in H34)
    assert sum(len(s)*w for s,w in dist.items()) == m
    for goal in range(2,156,2):
        assert all(all(b-a > goal for a,b in combinations(s,2)) for s in dist)
    starts = list(range(10_000_001,10_001_025,2))
    ns = sorted({n+h for n in starts for h in H34})
    prime = primes_up_to(max(18_000_000,max(ns)))
    facts = detect(ns)
    assert all(facts[n] == prime[n] for n in ns)
    scores = {}
    for name,w in [('uniform',[1]*len(starts)),('quadratic',[(i%17)**2 for i in range(len(starts))])]:
        old = evaluate(starts,H34,w,prime)
        new = evaluate(starts,H34,w,facts)
        assert old == new
        scores[name] = str(old)
    # An actual consecutive pair at the full width, eliminating a pointwise shortcut.
    start = prime.find(b'\1' + b'\0'*155 + b'\1')
    assert start > 1 and [h for h in H34 if prime[start+h]] == [0,156]
    return dict(source=SOURCE, scope="Final inequalities only. The finite swap uses test weights.",
                shifts=H34, lower_score=str(m), endpoint_budget=str(t),
                endpoint_budget_approx=float(t), cost_after_numerator_normalization=str(a-b),
                cases=77, smaller_targets_forced_by_mean=[],
                width154_with_34_shifts=False, search=stats, next_33_shifts=h33,
                consecutive_pair=[start,start+156], trial_starts=len(starts),
                values=len(ns), mismatches=0, scores=scores)


if __name__ == "__main__":
    print(json.dumps(inspect(), indent=2))
