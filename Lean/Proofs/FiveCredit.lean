module
public import PartnerCredit
public import PartnerFive

@[expose] public section


namespace PrimeWindows.Benchmark
open Finset FactorRange Filter Real Classical
noncomputable section

theorem combine_five {x j : ℕ} (hj : 15 ≤ j) (cap : x+2 ≤ (2^j)^21)
    {bs : List ℕ} (two : 2 ∈ bs) (three : 3 ∈ bs)
    {m c : ℝ} (fail : (eliminated x bs:ℝ) ≤ m) (population : c ≤ restricted x) :
    c-m-5*(2^j:ℝ)^13/(4*j) ≤ primeCount x := by
  have h := five_bound hj two three cap
  rw [accounting x bs] at population
  linarith only [h,fail,population]

def FiveBudget (a c ε : ℝ) : Prop :=
  ∀ k : ℕ, ∃ x y j : ℕ, k < y ∧ y < x ∧ 15 ≤ j ∧ x+2 ≤ (2^j)^21 ∧
    (eliminated x [2,3]:ℝ) + 5*(2^j:ℝ)^13/(4*j) + (a+ε)*forecast y < c*forecast x

theorem reuse {a c ε : ℝ} (old : RejectBudget a c ε) : FiveBudget a c ε := by
  intro k
  obtain ⟨x,y,j,hy,hx,jp,cap,hit⟩ := old (k+(2^15)^21)
  have big : 15 ≤ j := by
    by_contra! small
    have h := cap.trans (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 0 < 2) small.le) 21)
    omega
  refine ⟨x,y,j,by omega,hx,big,cap,?_⟩
  refine lt_of_le_of_lt (add_le_add (add_le_add le_rfl ?_) le_rfl) hit
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)) (by positivity)

theorem solve_five {a c ε : ℝ} (top : CountLimit a) (supply : SmallPool c)
    (pos : 0 < ε) (needed : FiveBudget a c ε) : PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨m,up⟩ := eventually_atTop.mp (top ε pos)
  obtain ⟨n,low⟩ := eventually_atTop.mp supply
  rw [TwinSpecification.unbounded]
  intro k
  obtain ⟨x,y,j,hy,hx,jp,cap,hit⟩ := needed (k+m+n)
  have bound := combine_five jp cap (bs:=[2,3]) (by simp) (by simp) le_rfl (low x (by omega))
  obtain ⟨p,inside,beyond⟩ := extract bound (up y (by omega)) (by linarith only [hit])
  exact ⟨p,by omega,(mem_filter.mp inside).2⟩

theorem total_change (x y j : ℕ) (ε : ℝ) :
    (0.348894*forecast x - (3.186442+ε)*forecast y - 5*(2^j:ℝ)^13/(4*j)) -
    (0.345435*forecast x - (3.18703+ε)*forecast y - 26*(2^j:ℝ)^13/(4*j)) =
      0.003459*forecast x + 0.000588*forecast y + 21*(2^j:ℝ)^13/(4*j) := by
  ring

#print axioms combine_five
#print axioms reuse
#print axioms solve_five
#print axioms total_change
end
end PrimeWindows.Benchmark
