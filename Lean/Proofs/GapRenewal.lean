module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-! The scalar density identity in SY Lemma 3.979, after measuring
length in units of y. Only integrability, the first interval, and
the recurrence are used. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section


structure Law (v : ℝ → ℝ) : Prop where
  finite : ∀ a b, 1 ≤ a → a ≤ b → IntervalIntegrable v volume a b
  initial : ∀ x ∈ Icc 1 2, v x = 1/x
  step : ∀ x ≥ 2, x*v x = 1 + ∫ t in 1..x-1, v t

theorem first_tangent {x : ℝ} (p : 0 < x) :
    1 + log x ≤ (4/7)*(x+1) := by
  have l : log (7/4) < 4/7 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4/7) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    exact lt_of_lt_of_le (by norm_num) e
  have h := Real.log_le_sub_one_of_pos (show 0 < x/(7/4) by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at h
  linarith only [l,h]

theorem integral_first {v : ℝ → ℝ} (h : Law v) {x : ℝ} (a : 1 ≤ x) (b : x ≤ 2) :
    (∫ t in 1..x, v t) = log x := by
  calc
    _ = ∫ t in (1:ℝ)..x, 1/t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le a]
      exact fun t ht => h.initial t ⟨ht.1,ht.2.trans b⟩
    _ = _ := by rw [integral_one_div_of_pos (by norm_num) (by linarith),div_one]

theorem layer {v : ℝ → ℝ} (h : Law v) (n : ℕ) {x : ℝ} (lo : 7/4 ≤ x) (hi : x ≤ 3+n) :
    v x ≤ 4/7 := by
  induction n generalizing x with
  | zero =>
    by_cases q : x ≤ 2
    · rw [h.initial x ⟨by linarith,q⟩]
      exact (div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith)
    push Not at q
    have g := h.step x q.le
    norm_num at hi
    rw [integral_first h (by linarith) (by linarith)] at g
    apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
    linarith only [g,first_tangent (show 0 < x-1 by linarith)]
  | succ n ih =>
    push_cast at hi
    by_cases q : x ≤ 3+n
    · exact ih lo q
    push Not at q
    have hn : (0:ℝ) ≤ n := by positivity
    have b : 2 ≤ x-1 := by linarith
    have a := h.finite 2 (x-1) (by norm_num) b
    have w := intervalIntegral.integral_mono_on b a
      (intervalIntegrable_const (c := (4/7:ℝ))) (fun t ht =>
        ih (by linarith only [ht.1]) (by linarith only [ht.2,hi]))
    rw [intervalIntegral.integral_const,smul_eq_mul] at w
    have g := h.step x (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (h.finite 1 2 le_rfl (by norm_num)) a,integral_first h (by norm_num) le_rfl] at g
    apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
    linarith only [g,w,first_tangent (show (0:ℝ) < 2 by norm_num)]

theorem high {v : ℝ → ℝ} (h : Law v) {x : ℝ} (lo : 7/4 ≤ x) : v x ≤ 4/7 := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact layer h n lo (by linarith)

theorem unit {v : ℝ → ℝ} (h : Law v) {x : ℝ} (lo : 1 ≤ x) : v x ≤ 1 := by
  by_cases b : 2 ≤ x
  · exact (high h (x := x) (by linarith)).trans (by norm_num)
  rw [h.initial x ⟨lo,(lt_of_not_ge b).le⟩]
  exact (div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith)

#print axioms first_tangent
#print axioms integral_first
#print axioms high
#print axioms unit

end
end PrimeWindows.Gap.Renewal
