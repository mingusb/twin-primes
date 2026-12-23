import BrunCenters

/-! The project's dyadic sieve implies convergence, without the twin prime
conjecture or any external table. This coarse tail bound is used for
convergence only. -/
namespace PrimeWindows.Brun
open Finset

open ShiftTest
noncomputable section

def cap (j : ℕ) : ℝ := partialSum (2^j+2) + 1152/(j:ℝ)

theorem step {j : ℕ} (big : 201 ≤ j) : cap (j+1) ≤ cap j := by
  let n := 2^j
  have h : 0 < j := by omega
  have hn : 0 < n := by unfold n; positivity
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pj : 0 < (j:ℝ) := by exact_mod_cast h
  let s := centers (n+2) (2*n+2)
  have b : (↑j+1:ℝ)^2 * (s.card:ℝ) ≤ 576*n := by
    exact_mod_cast ((Nat.mul_le_mul_left _ (centers_count n)).trans (TwinUpper.quantitative big))
  have bound : ∑ x ∈ s, weight x ≤ (s.card:ℝ)*(2/n) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    have low := (mem_Ico.mp (mem_filter.mp hx).1).1
    have ex : (n:ℝ)+2 ≤ x := by exact_mod_cast low
    unfold weight
    rw [show (2:ℝ)/n = 1/n + 1/n by ring]
    exact add_le_add (one_div_le_one_div_of_le pn (by linarith))
      (one_div_le_one_div_of_le pn (by linarith))
  have charge : (s.card:ℝ)*(2/n) ≤ 1152/(j:ℝ)-1152/(j+1:ℝ) := by
    have h1 : (j:ℝ)*(j+1)*(s.card:ℝ) ≤ 576*n :=
      (mul_le_mul_of_nonneg_right (by nlinarith : (j:ℝ)*(j+1) ≤ (j+1:ℝ)^2)
        (Nat.cast_nonneg _)).trans b
    field_simp
    linarith only [h1]
  have e : partialSum (n+2) + ∑ x ∈ s, weight x = partialSum (2*n+2) :=
    add_block (by omega)
  unfold cap
  rw [pow_succ,mul_comm (2^j)]
  push_cast
  change partialSum (2*n+2) + _ ≤ partialSum (n+2) + _
  linarith only [bound,charge,e]

theorem all_partial {j : ℕ} (large : 201 ≤ j) (n : ℕ) : partialSum n ≤ cap j := by
  have h : cap (j+n) ≤ cap j := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (step (j:=j+n) (by omega)).trans ih
  have p := Nat.lt_two_pow_self (n:=j+n)
  apply le_trans _ h
  apply le_add_of_le_of_nonneg (ordering (by omega)) (by positivity)

theorem converges : Summable term :=
  summable_of_sum_range_le nonneg (all_partial (j:=201) (by decide))

theorem enclose {j : ℕ} (big : 201 ≤ j) :
    partialSum (2^j+2) ≤ brun ∧ brun ≤ partialSum (2^j+2) + 1152/(j:ℝ) :=
  ⟨converges.sum_le_tsum _ (fun _ _ => nonneg _),
   Real.tsum_le_of_sum_range_le nonneg (all_partial big)⟩

theorem includes (n : ℕ) : partialSum n ≤ brun :=
  converges.sum_le_tsum _ (fun _ _ => nonneg _)

#print axioms converges
#print axioms enclose
end

end PrimeWindows.Brun
