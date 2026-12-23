"""Translate the published experiment to ordinary Lean terms.

Neither Python primality calls nor observation hashes are axioms. The emitted
certificates require proofs of primality, classification, all feature values,
and membership in the same interval. Unsupported facts stop translation.
"""
from __future__ import annotations
from functools import lru_cache
import argparse
import json
from math import isqrt
from pathlib import Path
from sympy import factorint
from pressure import DEFAULT, Pair, config, report
from fact_data import ROOT, atomic_file

HEADER = """namespace ShiftTest.Facts.Table
set_option maxRecDepth 8192
set_option synthInstance.maxSize 600
set_option maxHeartbeats 3000000
"""

def translate(f):
    t, args=f.test,f.args
    simple={'strict':'strict','square':'square','cube':'cube','small':'small',
            'repeat':'repeatDiv','divisor':'divisor','triple_divisor':'triple',
            'four_witness':'four','fermat':'fermat','lucas':'lucas','euler':'euler'}
    if t in simple:
        return '.'+simple[t]+''.join(' '+str(a) for a in args)
    if t=='cofactor_small':
        return '.after 1 .small'
    if t=='subdivisor':
        return f'.after 1 (.divisor {args[0]})'
    if t in ('cofactor','strong'):
        level,a=args
        if t=='strong' and not level:
            return f'.strong {a}'
        method='strong' if t=='strong' else 'fermat'
        return f'.after {level} (.{method} {a})'
    raise ValueError(f'No approved mapping for {f.name}')

def wrapped(items,width=90):
    rows=['  [']
    for i,s in enumerate(items):
        if i: rows[-1]+=','
        if len(rows[-1])+len(s)+2>width:
            rows.append('   ')
        elif i:
            rows[-1]+=' '
        rows[-1]+=s
    return '\n'.join(rows)+']'

def catalog(fs,sizes):
    small,stage,last=sizes
    if not all(f.test=='fermat' for f in fs[stage:]):
        raise ValueError('This certificate supports a Fermat-only last overlay')
    template = """import TableCollision

/-! Generated from the named TOML measurements, in their actual order.
The support check permits no unaccounted feature in the first two stages. -/
"""+HEADER+"""
def original : List Feature :=
"""+wrapped([translate(f) for f in fs[:small]])+"""

def sensors : List Feature := original ++
"""+wrapped([translate(f) for f in fs[small:stage]])+"""

def extra : List ℕ :=
"""+wrapped([str(f.args[0]) for f in fs[stage:]])+"""

def extended := sensors ++ extra.map Feature.fermat

theorem inventory : original.length = SMALL ∧ sensors.length = STAGE ∧
    extended.length = LAST ∧ sensors.all supported = true := by decide +kernel

theorem extend_many {X p q : ℕ} (c : Collision X p q (sensors.map read))
    (ok : ∀ a ∈ extra, fermat (p+2) a = fermat (q+2) a) :
    Collision X p q (extended.map read) := by
  refine ⟨c.toRows,?_⟩
  have tail : extra.map (fun a => fermat (p+2) a) = extra.map (fun a => fermat (q+2) a) :=
    List.map_congr_left ok
  have u := c.agree
  simp only [extended,profile,List.map_append,List.map_map,Function.comp_def,read] at u ⊢
  rw [u,tail]

#print axioms inventory
end ShiftTest.Facts.Table
"""
    return template.replace('SMALL',str(small)).replace('STAGE',str(stage)).replace('LAST',str(last))

@lru_cache(maxsize=None)
def nodes(n):
    if n<1024:
        return ()
    primes=sorted(map(int,factorint(n-1)))
    for a in range(2,n):
        if pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q in primes):
            break
    else:
        raise ArithmeticError(f'No primality witness for {n}')
    return tuple([(n,a,tuple(primes)),*(c for q in primes for c in nodes(q))])

def prime(name,n):
    entries=[f"    .lucas {{ root := {a}, primeFactors := {list(fs)} }}"
             for p,a,fs in dict.fromkeys(nodes(n))]
    return (f'theorem {name} : Nat.Prime {n} := by\n  primality (cert := .witnesses [\n'+
            ',\n'.join(entries)+'])\n')

def residues(name,n):
    out=[f'theorem {name} : Residues {n} := by','  constructor']
    for col in ['fb','sb','eb','lb']:
        out.append(f'  · simp only [{col},List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]')
        if col in ['eb','lb']:
            out.append('    norm_num ['+('euler' if col=='eb' else 'lucas')+']')
        out.append('    decide +kernel')
    return '\n'.join(out)+'\n'

def one(x,c,final):
    n,m=c.n,c.anchor
    ns='Expanded' if final else 'Initial'
    text=['import TableCatalog\n','/-! Linked-factor witness and a prime control in the very same interval. -/',
          HEADER+'namespace '+ns,'',
          f'def X : ℕ := {x}\ndef p : ℕ := {n-2}\ndef t : ℕ := {m-2}\n']
    for name,num in [('q_prime',c.q),('r_prime',c.r),('start_prime',n-2),('twin_start',m-2),('twin_end',m)]:
        text.append(prime(name,num))
    text.extend([residues('negative_readings',n),residues('positive_readings',m)])
    text.append(f"""theorem rows : Rows X p t := by
  refine ⟨inside.mpr ?_,inside.mpr ?_,start_prime,twin_start,?_,twin_end,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · have e : p+2 = {c.q} * {c.r} := by decide +kernel
    rw [e]
    exact Nat.not_prime_mul q_prime.ne_one r_prime.ne_one
  · apply product_shape (w:={isqrt(n)}) q_prime r_prime <;> decide +kernel
  · exact prime_shape twin_end (by decide +kernel)

theorem collide : Collision X p t (sensors.map read) :=
  from_residues rows negative_readings positive_readings inventory.2.2.2

theorem initial_floor (u v : ℕ) : min u v ≤
    overlap (sensors.map read) (truePairs X) (otherPairs X) u v :=
  collide.overlap_floor u v

theorem no_classifier :
    ¬ ∃ f : ℕ → List ℕ → Prop, ∀ i ∈ looseRows X,
      f X (profile (sensors.map read) i) ↔ (i+2).Prime := collide.impossible
""")
    if final:
        text.append("""theorem all_columns : Collision X p t (extended.map read) := by
  apply extend_many collide
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide +kernel

theorem expanded_obstruction :
    ¬ ∃ f : ℕ → List ℕ → Prop, ∀ i ∈ looseRows X,
      f X (profile (extended.map read) i) ↔ (i+2).Prime := all_columns.impossible

#print axioms all_columns
#print axioms expanded_obstruction""")
    # A non-unit base at q always witnesses failure for n = q*r.
    a = next(i for i in range(2, c.q+1) if pow(i, n-1, n) != 1)
    text.append(f"""theorem first_distinction :
    (∀ a ∈ List.range' 2 {a-2}, fermat (p+2) a = fermat (t+2) a) ∧
    fermat (p+2) {a} = 2 ∧ fermat (t+2) {a} = 1 := by
  refine ⟨?_,by decide +kernel⟩
  have h : (List.range' 2 {a-2}).all (fun a => fermat (p+2) a == fermat (t+2) a) = true := by
    decide +kernel
  exact fun a ha => eq_of_beq (List.all_eq_true.mp h a ha)

#print axioms first_distinction""")
    text.extend(['#print axioms no_classifier','#print axioms initial_floor','end '+ns,'end ShiftTest.Facts.Table',''])
    return '\n'.join(text)

def modules(doc,result):
    _,fs,sizes,sources=config(doc)
    if len(sources)!=2 or len(sizes)!=3:
        raise ValueError('The paper compares two challenges and three stages')
    rows=[Pair(**{key:r[key] for key in ('label','q','r','offset')}) for r in result['cases']]
    if [r.label for r in rows]!=[s.label for s in sources]:
        raise ValueError('Missing or mislabeled rows')
    x=result['X']
    if report(fs,sizes,x,rows)!=result:
        raise ValueError('Case data mismatch')
    return {'TableCatalog':catalog(fs,sizes),
            'InitialWitness':one(x,rows[0],False),'ExpandedWitness':one(x,rows[1],True)}

def emit(doc,casepath,out,check=False):
    src=modules(doc,json.loads(casepath.read_text()))
    for m,text in src.items():
        path=out/(m+'.lean')
        if check:
            if path.read_text()!=text:
                raise ValueError('Regenerate '+str(path))
        else:
            atomic_file(path,text.encode())
    print('Checked' if check else 'Emitted',len(src),'Lean modules')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--config',type=Path,default=DEFAULT)
    p.add_argument('--cases',type=Path,default=ROOT/'.fact-cache/challenge.json')
    p.add_argument('--out',type=Path,default=ROOT/'.fact-cache/generated')
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    emit(a.config,a.cases,a.out,a.check)
