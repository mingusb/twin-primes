"""Check all five quoted lower scores against all 87 smaller even gaps.

This tests implications of first moments alone, never treats the quoted
lower bounds as actual hit rates. Source ratios documented in weighted_swap.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
from weighted_swap import H, rows


def inspect():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    assert len(H) == len(set(H)) == 38 and min(H) == 0 and max(H) == 176
    assert [(a, b) for a, b in combinations(H, 2) if b-a > 174] == [(0, 176)]
    probs = []
    goals = range(2, 176, 2)
    for p, a, d, j, h in rows:
        mean = Q(p + a + 10*j + 10000*h, 10000*d)
        assert Q("1.000000059356864") < mean < Q("1.000007") < Q(38, 37)
        extra = mean - 1
        freq = { (x,): mean/38 - (extra if x in (0, 176) else 0) for x in H }
        freq[(0, 176)] = extra
        assert min(freq.values()) >= 0 and sum(freq.values()) == 1
        assert sum(len(s)*w for s,w in freq.items()) == mean
        assert all(sum(w for s,w in freq.items() if x in s) == mean/38 for x in H)
        for g in goals:
            assert sum(w for s,w in freq.items() if any(
                abs(a-b) <= g for a,b in combinations(s, 2))) == 0
        probs.append(dict(mean=str(mean), endpoint_pair=str(extra),
                          single_endpoint=str(freq[(0,)]), single_interior=str(mean/38)))
    assert len(probs) == 5 and len(goals) == 87
    return dict(source='Song and Yue, arXiv:2612.03693v1, D.35–36',
                scope='Lower scores and equal marginals only. No assertion of prime frequencies.',
                offsets=H, mean_limit='38/37', scenarios=probs,
                smaller_even_gaps_tested=list(goals), combinations_checked=len(goals)*len(probs),
                smaller_gaps_forced_by_these_moments=[])


if __name__ == "__main__":
    print(json.dumps(inspect(), indent=2))
