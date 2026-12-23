module
public import PartnerQuarter
public import SieveReprice

@[expose] public section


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




#print axioms combine_quarter
#print axioms solve_quarter
end
end PrimeWindows.Benchmark
