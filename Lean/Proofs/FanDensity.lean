module
public import RenewalLaw

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Gap.Renewal Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1200000

theorem tangent {x : ℝ} (p : 0 < x) :
    1 + log x ≤ 0.567144*(x+1) := by
  have l : log (1/0.567144) < 0.567144 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.567144) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    norm_num
    refine lt_of_lt_of_le ?_ e
    norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < x/(1/0.567144) by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at h
  linarith only [l,h]

theorem layer {v : ℝ → ℝ} (h : Law v) (n : ℕ) {x : ℝ} (lo : 2 ≤ x) (hi : x ≤ 3+n) :
    v x ≤ 0.567144 := by
  induction n generalizing x with
  | zero =>
    have g := h.step x lo
    norm_num at hi
    rw [integral_first h (by linarith) (by linarith)] at g
    apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
    linarith only [g,tangent (show 0 < x-1 by linarith)]
  | succ n ih =>
    push_cast at hi
    by_cases q : x ≤ 3+n
    · exact ih lo q
    push Not at q
    have hn : (0:ℝ) ≤ n := by positivity
    have b : 2 ≤ x-1 := by linarith
    have a := h.finite 2 (x-1) (by norm_num) b
    have w := intervalIntegral.integral_mono_on b a
      (intervalIntegrable_const (c := (0.567144:ℝ))) (fun t ht =>
        ih (by linarith only [ht.1]) (by linarith only [ht.2,hi]))
    rw [intervalIntegral.integral_const,smul_eq_mul] at w
    have g := h.step x (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (h.finite 1 2 le_rfl (by norm_num)) a,integral_first h (by norm_num) le_rfl] at g
    apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
    linarith only [g,w,tangent (show (0:ℝ) < 2 by norm_num)]

theorem refined {v : ℝ → ℝ} (h : Law v) {x : ℝ} (lo : 2 ≤ x) : v x ≤ 0.567144 := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact layer h n lo (by linarith)

theorem wu {x : ℝ} (h : 2 ≤ x) : Buchstab.density x ≤ 0.567144 :=
  refined Buchstab.density_law h

#print axioms wu
