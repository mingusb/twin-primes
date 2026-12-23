"""Proof-generating selection search using Ahmad's simultaneous deletion.
Each node proves a universal statement about finite integer sets.  The
Python search is untrusted.  Lean checks each omission and each branch.
"""
from functools import cache
from itertools import combinations
from math import isqrt

def primes(k):
    return tuple(p for p in range(2,k+1) if all(p%d for d in range(2,isqrt(p)+1)))

def delete(P,*qs):
    return tuple(p for p in P if p not in qs)

def search(k):
    @cache
    def single(P):
        if not P:
            return k
        return min(n+(n-1)//(p-1) for p in P for n in [single(delete(P,p))])

    @cache
    def best(P):
        if not P:
            return k,()
        m,action = min((n+(n-1)//(p-1),(p,)) for p in P for n in [best(delete(P,p))[0]])
        while m>k:
            b=m-1
            tight=[p for p in P if b-b//p+1==best(delete(P,p))[0]]
            mass={p:b//p*((b//p+1)*p-b) for p in tight}
            edges={(p,q) for p,q in combinations(tight,2)
                   if b+1-b//p-b//q>=best(delete(P,p,q))[0]}
            def branch(pref,avail,score):
                if score>b and len(pref)>1:
                    return pref
                if score+sum(mass[p] for p in avail)<=b:
                    return
                for i,p in enumerate(avail):
                    r=branch(pref+(p,),[q for q in avail[i+1:] if (p,q) in edges],score+mass[p])
                    if r:
                        return r
            step=branch((),tight,0)
            if not step:
                break
            m,action=b,step
        return m,action
    return single,best

def lit(P):
    return '{'+','.join(map(str,P))+'}' if P else '∅'

def emit(k,best,root):
    out=[]
    name=lambda P:'node'+str(sum(1<<i for i,p in enumerate(primes(k)) if p in P))
    @cache
    def prove(P):
        m,U=best(P)
        code=['theorem '+name(P)+' : Wins '+str(k)+' '+lit(P)+' '+str(m)+' := by']
        if not P:
            code+=['  exact done '+str(k)]
        elif len(U)==1:
            p,=U
            A=delete(P,p)
            prove(A)
            code+=['  apply step (p := %d) (n := %d) (by decide) (by decide)'%(p,best(A)[0]),
                   '  rw [show ('+lit(P)+' : Finset ℕ).erase '+str(p)+' = '+lit(A)+' by decide]',
                   '  exact '+name(A)]
        else:
            cases=' | '.join(['rfl']*len(U))
            code+=['  apply joint (U := '+lit(U)+') (by decide) (by decide) (by decide +kernel)',
                   '  intro p hp q hq lt',
                   '  simp only [mem_insert, mem_singleton] at hp hq',
                   '  rcases hp with '+cases+' <;> rcases hq with '+cases+' <;> try omega']
            for p,q in combinations(U,2):
                A=delete(P,p,q)
                prove(A)
                code+=['  · unfold Choice',
                       '    rw [show (('+lit(P)+' : Finset ℕ).erase '+str(p)+').erase '+str(q)+' = '+lit(A)+' by decide]',
                       '    intro S h','    exact '+name(A)+' S ((by decide : '+str(best(A)[0])+' ≤ '+str(m)+'+1-('+str(m)+'/'+str(p)+'+'+str(m)+'/'+str(q)+')).trans h)']
        out.append('\n'.join(code)+'\n')
    prove(root)
    return '\n'.join(out),name(root)

def article(k,verbose=True):
    root=primes(k)
    single,best=search(k)
    m=best(root)[0]
    if verbose:
        print(k,[(single(root[i:]),best(root[i:])[0]) for i in range(4)])
    lemmas,final=emit(k,best,root)
    return f"""import GapSelect

/-! Search certificate from sieve154/extract.py. -/
namespace PrimeWindows.Gap.Extract.Sites{k}
open Finset

{lemmas}
theorem select (S : Finset ℕ) (h : {m} ≤ S.card) :
    ∃ H ⊆ S, H.card = {k} ∧ Admissible H :=
  finish {final} (by decide +kernel) S h

#print axioms select
end PrimeWindows.Gap.Extract.Sites{k}
"""

if __name__=='__main__':
    import argparse
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k',nargs='?',type=int,default=34)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    f=Path(__file__).resolve().parent.parent/f'GapExtract{args.k}.lean'
    code=article(args.k)
    if args.check:
        assert f.read_text()==code
    else:
        f.write_text(code)
