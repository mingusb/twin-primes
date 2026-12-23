import PartnerQuarter
import SieveReprice

/-! Simultaneous changes in both sieve prices and the two-base test. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange Filter Real Classical
noncomputable section

theorem combine_quarter {x j : ℕ} (hj : 15 ≤ j) (cap : x+2 ≤ (2^j)^21)
    {bs : List ℕ} (two : 2 ∈ bs) (three : 3 ∈ bs)
    {m c : ℝ} (fail : (eliminated x bs:ℝ) ≤ m) (population : c ≤ restricted x) :
    c-m-5*(2^j:ℝ)^13/(16*j) ≤ primeCount x := by
  have h := Rectangle.quarter_bound hj two three cap
  rw [accounting x bs] at population
  linarith only [h,fail,population]

def QuarterBudget (a c ε : ℝ) : Prop :=
  ∀ k : ℕ, ∃ x y j : ℕ, k < y ∧ y < x ∧ 15 ≤ j ∧ x+2 ≤ (2^j)^21 ∧
    (eliminated x [2,3]:ℝ) + 5*(2^j:ℝ)^13/(16*j) + (a+ε)*forecast y < c*forecast x

theorem quarter_reuse {a c ε : ℝ} (old : FiveBudget a c ε) : QuarterBudget a c ε := by
  intro k
  obtain ⟨x,y,j,hy,hx,jp,cap,hit⟩ := old k
  refine ⟨x,y,j,hy,hx,jp,cap,?_⟩
  have h : 0 < j := by omega
  have cmp : 5*(2^j:ℝ)^13/(16*j) ≤ 5*(2^j:ℝ)^13/(4*j) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact lt_of_le_of_lt (add_le_add (add_le_add le_rfl cmp) le_rfl) hit

theorem solve_quarter {a c ε : ℝ} (top : CountLimit a) (supply : SmallPool c)
    (pos : 0 < ε) (needed : QuarterBudget a c ε) : PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨m,up⟩ := eventually_atTop.mp (top ε pos)
  obtain ⟨n,low⟩ := eventually_atTop.mp supply
  rw [TwinSpecification.unbounded]
  intro k
  obtain ⟨x,y,j,hy,hx,jp,cap,hit⟩ := needed (k+m+n)
  have bound := combine_quarter jp cap (bs:=[2,3]) (by simp) (by simp) le_rfl (low x (by omega))
  obtain ⟨p,inside,beyond⟩ := extract bound (up y (by omega)) (by linarith only [hit])
  exact ⟨p,by omega,(mem_filter.mp inside).2⟩


theorem quarter_change (x y j : ℕ) (ε : ℝ) :
    (allowance 3.176883 0.353953 ε x y - 5*(2^j:ℝ)^13/(16*j)) -
    (allowance 3.18703 0.345435 ε x y - 26*(2^j:ℝ)^13/(4*j)) =
      0.008518*forecast x + 0.010147*forecast y + 99*(2^j:ℝ)^13/(16*j) := by
  unfold allowance
  ring

theorem apply_quarter (p : Policy) {ε : ℝ} (e : 0 < ε)
    (need : QuarterBudget p.a p.c ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve_quarter p.ceiling p.part e need

#print axioms combine_quarter
#print axioms quarter_reuse
#print axioms solve_quarter
#print axioms quarter_change
#print axioms apply_quarter
end
end PrimeWindows.Benchmark
