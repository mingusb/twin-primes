module
public import GapRenewal

@[expose] public section


/-! Improving the second term of the one-coordinate estimate. A
quarter of a threshold suffices to enter the sharper density range.
The remaining integral has exponential tail below 0.024. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section


def kernel (t : ℝ) := exp (-15*t)

theorem integrate (a b : ℝ) :
    (∫ t in a..b, kernel t) = (kernel a-kernel b)/15 := by
  unfold kernel
  rw [intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-15:ℝ) ≠ 0),
    integral_exp,smul_eq_mul]
  ring

theorem quarter : kernel (1/4) ≤ 0.024 := by
  have t := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 15/4) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  unfold kernel
  rw [show (-15:ℝ)*(1/4) = -(15/4) by norm_num,Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith only [t])

theorem weighted {a b c : ℝ} {f : ℝ → ℝ} (h : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (p : ∀ t ∈ Icc a b, f t ≤ c*kernel t) :
    (∫ t in a..b, f t) ≤ c*((kernel a-kernel b)/15) := by
  have cont : Continuous (fun t => c*kernel t) := by unfold kernel; fun_prop
  have z := intervalIntegral.integral_mono_on h hf (cont.intervalIntegrable _ _) p
  rwa [intervalIntegral.integral_const_mul,integrate] at z

structure Contribution (v f : ℝ → ℝ) (x : ℝ) : Prop where
  finite : ∀ a b, 0 ≤ a → a ≤ b → b ≤ x-1 → IntervalIntegrable f volume a b
  point : ∀ t ∈ Icc 0 (x-1), f t ≤ v (x-t)*kernel t

theorem short {v f : ℝ → ℝ} {x : ℝ} (h : Law v) (a : 1 ≤ x)
    (z : Contribution v f x) :
    (∫ t in (0:ℝ)..x-1, f t) ≤ 1/15 := by
  have b : 0 ≤ x-1 := by linarith
  have e := weighted b (z.finite 0 (x-1) le_rfl b le_rfl)
    (c := 1) (fun t ht => (z.point t ht).trans
      (mul_le_mul_of_nonneg_right (unit h (by linarith only [ht.2])) (Real.exp_pos _).le))
  have k : kernel 0 = 1 := by simp [kernel]
  have ne : 0 < kernel (x-1) := Real.exp_pos _
  linarith only [e,k,ne]

theorem long {v f : ℝ → ℝ} {x : ℝ} (h : Law v) (a : 2 ≤ x)
    (z : Contribution v f x) :
    (∫ t in (0:ℝ)..x-1, f t) ≤ 0.582/15 := by
  have hl : (0:ℝ) ≤ 1/4 := by norm_num
  have hr : 1/4 ≤ x-1 := by linarith
  have l := z.finite 0 (1/4) le_rfl hl hr
  have r := z.finite (1/4) (x-1) hl hr le_rfl
  have e := weighted hl l (c := 4/7) (fun t ht =>
    (z.point t ⟨ht.1,ht.2.trans hr⟩).trans
      (mul_le_mul_of_nonneg_right (high h (by linarith only [a,ht.2])) (Real.exp_pos _).le))
  have g := weighted hr r (c := 1) (fun t ht =>
    (z.point t ⟨hl.trans ht.1,ht.2⟩).trans
      (mul_le_mul_of_nonneg_right (unit h (by linarith only [ht.2])) (Real.exp_pos _).le))
  have k : kernel 0 = 1 := by simp [kernel]
  have ne : 0 < kernel (x-1) := Real.exp_pos _
  rw [← intervalIntegral.integral_add_adjacent_intervals l r]
  linarith only [e,g,k,ne,quarter]

#print axioms quarter
#print axioms short
#print axioms long

end
end PrimeWindows.Gap.Renewal
