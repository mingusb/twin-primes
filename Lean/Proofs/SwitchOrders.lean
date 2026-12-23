module
public import SwitchColumn

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

/-! Check the scale requirements before taking any discrepancy
estimate. The split of the modulus is allowed to depend on the short
prime variable, but not on the particular prime inside its interval. -/
open TwinCharge

inductive Demand
| moved
| row (w : Row) (a : Active w)

/-- No primality test on the product minus two enters here. -/
def possible (w : Row) (x : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  let (r,s,q) := p
  r.Prime ∧ s.Prime ∧ q.Prime ∧ r < s ∧ s < q ∧ r*s*q ≤ x+2 ∧
     w.lo ≤ size x r ∧ size x r < w.hi ∧ w.minU (size x r) ≤ size x s

def source (x : ℕ) (a : Demand) (n r : ℕ) : Prop :=
  match a with
  | .moved => 0 < TwinBins.repair (weight (trial x).next (n+2)) ∧ r = (n+2).minFac
  | .row w _ => ∃ s q : ℕ, possible w x (r,s,q) ∧ n+2 = r*s*q

theorem locate_source {a : Demand} (hx : 1 < x) (h : source x a n r) :
    r.Prime ∧ r ∣ n+2 ∧ 1/12 ≤ size x r ∧ size x r < 1/3 := by
  cases a with
  | moved =>
    obtain ⟨v,rfl⟩ := h
    exact point20 hx v
  | row w e =>
    obtain ⟨s,q,p,l⟩ := h
    change r.Prime ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ w.lo ≤ size x r ∧ size x r < w.hi ∧ _ at p
    refine ⟨p.1,?_,?_⟩
    · rw [l,mul_assoc]; exact dvd_mul_right _ _
    · have b := p.2.2.2.2.2.2
      rcases e with rfl|rfl|rfl <;> norm_num [r12,r13,r14] at b <;>
        constructor <;> linarith [b.1,b.2.1]

/-- Every term which can be charged to either problem admits the same
four choices of packing even before filtering on primality of n. -/
theorem prepare {a : Demand} (hx : 1 < x) (h : source x a n r)
    (hz : 0 < z) (ht : z ≤ 1/100000) (width : size x r ≤ v ∧ v ≤ size x r + z/2)
    {b : ℝ} (atom : Atom z L) (f : 0 ≤ b) (extra : b ≤ z/2) :
    r.Prime ∧ r ∣ n+2 ∧ CanUse (b::L) v (z/40) :=
  let i := locate_source hx h
  ⟨i.1,i.2.1,locate hz ht i.2.2 width atom f extra⟩

def pre (w : Row) (x : ℕ) :=
  let m := Icc 2 (x+2)
  (m ×ˢ m ×ˢ m).filter (possible w x)
def plus (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2

theorem before_test (w : Row) (x : ℕ) :
    hits w x = ∑ p ∈ pre w x, if (plus p-2).Prime then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold hits pre
  refine congrArg (fun t : Finset (ℕ × ℕ × ℕ) => (t.card:ℝ)) ?_
  ext ⟨r,s,q⟩
  rw [mem_filter,mem_filter,mem_filter]
  simp only [select,possible,plus]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,i,j,k,l⟩
    exact ⟨⟨a,b,c,d,e,f,g,j,k,l⟩,i⟩
  · rintro ⟨⟨a,b,c,d,e,f,g,j,k,l⟩,i⟩
    exact ⟨a,b,c,d,e,f,g,i,j,k,l⟩

#print axioms prepare
#print axioms before_test

end
end Calculator.Switching
