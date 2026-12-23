module
public import WheelMiddle

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def fee (z : ℝ) := |res ∅ (z^2)| / z^2
def outer (z : ℝ) := 0.48 * (log z-1)/z^2
def tail (z : ℝ) := 0.48 * log z/z
def control (k : ℝ) (F : ℝ → ℝ) :=
  ∀ a b z : ℝ, k ≤ a → a ≤ b → b ≤ z → 0 < z →
    (b-a)*fee z ≤ F a-F b

theorem decrease {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (d : ∀ x ∈ Icc a b, ∃ r : ℝ, HasDerivAt f r x ∧ r ≤ 0) :
    f b ≤ f a := by
  have h : AntitoneOn f (Icc a b) := by
    have t : DifferentiableOn ℝ f (Icc a b) := by
      intro x h
      obtain ⟨r,v,_⟩ := d x h
      exact v.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) t.continuousOn (t.mono interior_subset) ?_
    intro x hx
    obtain ⟨r,v,u⟩ := d x (interior_subset hx)
    rwa [v.deriv]
  exact h (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab

theorem slow {a b : ℝ} (ha : 5 ≤ a) (h : a ≤ b) : outer b ≤ outer a := by
  refine decrease h ?_
  rintro x ⟨ha',_⟩
  have w : 5 ≤ x := ha.trans ha'
  have p : 0 < x := by linarith
  have j := A_bounds.2.1.1.trans (Real.log_le_log (by norm_num) w)
  have d := (((Real.hasDerivAt_log p.ne').sub_const 1).const_mul (0.48:ℝ)).div
    ((hasDerivAt_id' x).pow 2) (show x^2 ≠ 0 by positivity)
  refine ⟨_,d,div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
  change 0.48 * x⁻¹ * x^2 - 0.48*(log x-1)*((↑(2:ℕ):ℝ)*x^(2-1:ℕ)*1) ≤ 0
  norm_num
  field_simp
  linarith

theorem side (x : ℝ) (p : 0 < x) : HasDerivAt tail (-(outer x)) x := by
  have d := ((Real.hasDerivAt_log p.ne').const_mul (0.48:ℝ)).div
    (hasDerivAt_id' x) p.ne'
  convert d using 1
  · rfl
  unfold outer
  field_simp
  ring

theorem top : control 5 tail := by
  intro a b z ha hab hb hp
  have eq : (tail b + fee z*b) ≤ (tail a + fee z*a) := by
    refine decrease (f:=fun x => tail x + fee z*x) hab ?_
    rintro x ⟨l,u⟩
    have px : 0 < x := by linarith
    have hz := (ha.trans hab).trans hb
    refine ⟨_,(side x px).add ((hasDerivAt_id' x).const_mul (fee z)),?_⟩
    have w : fee z ≤ outer z := div_le_div_of_nonneg_right (far hz) (sq_nonneg _)
    linarith only [w,slow (ha.trans l) (u.trans hb)]
  linarith

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
