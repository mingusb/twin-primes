import SwitchPointwise

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

/-! The packing proof produces three capacity exponents. The caller
must exhibit actual finite weights in those capacities, a covering
identity on integers and the requisite coprime main term. -/
variable {a : Demand} {k : Kernel}

structure Job (a : Demand) (x : ℕ) (z : ℝ) where
  big : 1 < x
  margin : 0 < z
  small : z ≤ 1/100000
  n : ℕ
  p : ℕ
  hit : source x a n p
  u : ℝ
  localScale : size x p ≤ u ∧ u ≤ size x p+z/2
  slots : List ℝ
  rule : Atom z slots
  supplement : ℝ
  reserve : 0 ≤ supplement ∧ supplement ≤ z/2

structure Plan (j : Job a x z) where
  A : ℝ
  B : ℝ
  C : ℝ
  nonneg : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C
  occurrence : Packed (j.supplement::j.slots) A B C
  small : A ≤ j.u-z/40
  second : 2*j.u+B+2*C ≤ 1-15*(z/40)
  third : 2*j.u+5*B+2*C ≤ 2-40*(z/40)

theorem Job.available (j : Job a x z) : Nonempty (Plan j) := by
  have v := prepare j.big j.hit j.margin j.small j.localScale j.rule j.reserve.1 j.reserve.2
  obtain ⟨A,B,C,p,q,r,m,d,e,f⟩ := v.2.2
  exact ⟨A,B,C,⟨p,q,r⟩,m,d,e,f⟩

def Plan.holds {j : Job a x z} (p : Plan j) (k : Kernel) :=
  Physical k j.u ∧ k.A.sized k.y p.A ∧ k.B.sized k.y p.B ∧ k.C.sized k.y p.C

theorem Plan.allowed {j : Job a x z} (p : Plan j) (h : p.holds k) : Testable k (z/40) :=
  ⟨_,_,_,_,h.1,h.2.1,h.2.2.1,h.2.2.2,p.small,p.second,p.third⟩

def Ledger.principal (l : Ledger a x) :=
  (∑ n ∈ l.pages, l.tail n)+l.applyTo (fun k => sweep k expected)
def Ledger.reserve (l : Ledger a x) (B : ℕ) := l.applyTo (fun k => envelope k.y B)

def Ledger.valid (l : Ledger a x) (z : ℝ) (N : ℕ) :=
  ∀ i ∈ l.ix, N ≤ (l.kernel i).y ∧
    ∃ (j : Job a x z) (p : Plan j), p.holds (l.kernel i)

theorem uniform (h : AP) (e : 0 < z) (B : ℕ) :
    ∃ N : ℕ, ∀ {x : ℕ} {a : Demand} (l : Ledger a x), l.valid z N →
     actual x a ≤ l.principal+l.reserve B := by
  obtain ⟨N,n⟩ := price h (z/40) (by positivity) B
  refine ⟨N,fun l v => (pointwise l).trans ?_⟩
  unfold Ledger.principal Ledger.reserve Ledger.applyTo
  rw [add_assoc,← sum_add_distrib]
  apply add_le_add le_rfl
  refine sum_le_sum fun i hi => ?_
  obtain ⟨y,j,p,t⟩ := v i hi
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (n _ y (p.allowed t)) (l.positive i hi)

/-- Only limits of majorant costs, at scales large enough for any
prescribed N. No bound on the prime count of a given row occurs here. -/
def Affordable (a : Demand) (c : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ z : ℝ, 0 < z ∧ ∃ B : ℕ, ∀ N : ℕ,
    ∀ᶠ x : ℕ in atTop, ∃ l : Ledger a x, l.valid z N ∧
      l.principal ≤ (c+δ)*forecast x ∧ l.reserve B ≤ δ*forecast x

theorem from_budget (h : AP) {c : ℝ} (u : Affordable a c) :
    TwinCharge.up (fun x => actual x a) c := by
  intro ε p
  obtain ⟨t,v,B,m⟩ := u (ε/2) (by positivity)
  obtain ⟨N,e⟩ := uniform h v B
  filter_upwards [m N] with x g
  obtain ⟨l,w,f,s⟩ := g
  apply (e l w).trans
  linarith only [f,s]

#print axioms Job.available
#print axioms uniform
#print axioms from_budget

end
end Calculator.Switching
