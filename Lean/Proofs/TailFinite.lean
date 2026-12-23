module
public import Strip.SurvivorMain
public import Strip.SurvivorAP

@[expose] public section


/-! Discount an observation by a factor of two for each distinct
small prime that divides the neighbor. The full count Ω is only
used in the lower comparison on rows with few factors. -/
namespace GapTwo.Tail
open Strip Strip.Survivor Finset Classical Filter
open ArithmeticFunction hiding log
noncomputable section

def Good (P : Finset ℕ) : Prop := ∀ q ∈ P, 3 ≤ q ∧ q.Prime
def hit (P : Finset ℕ) (n : ℕ) := P.filter fun q => q ∣ n
def few (X k : ℕ) := (primes X).filter fun p => cardFactors (p+2) ≤ k

variable {P S : Finset ℕ} {X k n : ℕ}

theorem Good.sub (h : Good P) (s : S ⊆ P) : Good S :=
  fun q m => h q (s m)



theorem sub_iff (h : Good P) (s : S ⊆ P) (v : 0 < n) :
    S ⊆ hit P n ↔ modulus S ∣ n := by
  constructor
  · intro u
    have e : S ⊆ n.primeFactors := by
      intro q m
      exact Nat.mem_primeFactors.mpr ⟨(h _ (s m)).2,(mem_filter.mp (u m)).2,v.ne'⟩
    exact (prod_dvd_prod_of_subset S n.primeFactors id e).trans (Nat.prod_primeFactors_dvd n)
  intro dv q hq
  exact mem_filter.mpr ⟨s hq,(dvd_prod_of_mem id hq).trans dv⟩




end
end GapTwo.Tail
