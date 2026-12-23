"""Exhaust the finite admissibility condition in Theorem 1.1 of OpenAI,
Improved short gaps between primes (2026), using the project's prime sieve.
This does not verify the analytic theorem. Python 3.10+.
"""
from cutoff_scan import primes_up_to
from collections import Counter

published = (0,2,6,12,20,26,30,32,36,42,48,50,56,60,68,72,78,86,90,92,
             98,102,110,116,120,126,132,138,140,146,152,156,158,162,168,
             170,176,180,182,186)

def primes(k):
    return [p for p, yes in enumerate(primes_up_to(k)) if yes]

def admissible(h):
    return len(set(h)) == len(h) and all(
        len({x%p for x in h}) < p for p in primes(len(h)))

def witness(width, k):
    # Translate the first offset to 0. Every offset must be even by p=2.
    values = tuple(range(0,width+1,2))
    masks = {p:tuple(sum(1<<j for j,v in enumerate(values) if v%p==r)
                     for r in range(p)) for p in primes(k) if p>2}
    stats=Counter()
    def visit(pool,left):
        stats["nodes"]+=1
        if pool.bit_count()<k:
            stats["too_small"]+=1
            return None
        for i,p in enumerate(left):
            # If the pool already misses a residue, every subset does.
            if not all(pool & m for m in masks[p]): continue
            # 0 must stay, so the omitted residue cannot be 0.
            for m in masks[p][1:]:
                res=visit(pool & ~m,left[i+1:])
                if res is not None: return res
            return None
        h=tuple(v for j,v in enumerate(values) if (pool>>j)&1)[:k]
        assert h[0]==0 and len(h)==k and admissible(h)
        return h
    return visit((1<<len(values))-1,tuple(masks)),stats

if __name__=="__main__":
    assert len(published)==40 and admissible(published)
    for k,w in [(40,184),(40,186),(39,184)]:
        h,stats=witness(w,k)
        print(k,w,dict(stats),h,flush=True)

