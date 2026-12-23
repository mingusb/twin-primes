module
public import WheelSlope

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def splice (k d : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  if x ≤ k then d*(k-x)+F k else F x

theorem lower_step {k j d : ℝ} {F : ℝ → ℝ} (h : control k F)
    (w : ∀ z, j ≤ z → 0 < z → fee z ≤ d) : control j (splice k d F) := by
  intro a b z ha hab hb hz
  have v := w z ((ha.trans hab).trans hb) hz
  by_cases r : b ≤ k
  · rw [splice,ite_eq_left (hab.trans r),splice,ite_eq_left r]
    linarith only [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hab)]
  rw [splice,splice,ite_eq_right r]
  by_cases y : a ≤ k
  · rw [ite_eq_left y]
    linarith only [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr y), h k b z le_rfl (le_of_not_ge r) hb hz]
  rw [ite_eq_right y]
  exact h a b z (le_of_not_ge y) hab hb hz

theorem from_two {z : ℝ} (hz : 2 ≤ z) : fee z ≤ 0.031 := by
  have hp : 0 < z := by linarith
  by_cases t : 5 ≤ z
  · have a : fee z ≤ outer z := div_le_div_of_nonneg_right (far t) (sq_nonneg _)
    refine a.trans ((slow le_rfl t).trans ?_)
    unfold outer
    linarith only [A_bounds.2.1.2]
  have h := Grid.middle (x:=z^2) (by nlinarith) (by nlinarith)
  exact (div_le_iff₀ (pow_pos hp 2)).mpr (h.2.2.1 (by nlinarith))

theorem all_steps (z : ℝ) (hz : 0 < z) : fee z ≤ 0.145 := by
  by_cases l : 2 ≤ z
  · exact (from_two l).trans (by norm_num)
  rw [fee,div_le_iff₀ (pow_pos hz 2)]
  rcases le_total (z^2) 0.029 with a|a
  · exact tiny (pow_pos hz 2) a
  exact (Grid.middle a (by nlinarith)).1

def price := splice 2 0.145 (splice 5 0.031 tail)
theorem coupon : control 0 price :=
  lower_step (lower_step top (fun _ a _ => from_two a)) (fun z _ => all_steps z)

theorem high_price {x : ℝ} (h : 5 ≤ x) : price x = tail x := by
  unfold price splice
  rw [ite_eq_right (by linarith : ¬ x ≤ 2)]
  split
  next a =>
    rw [show x = 5 by linarith]
    ring
  rfl

theorem cheap {x : ℝ} (h : x ≤ 2) :
    price x = 0.145*(2-x)+0.031*3+tail 5 := by
  unfold price splice
  rw [ite_eq_left h,ite_eq_left (by norm_num : (2:ℝ) ≤ 5)]
  ring

theorem plus (x : ℝ) : 0 ≤ price x := by
  have a : ∀ t : ℝ, 5 ≤ t → 0 ≤ tail t := by
    intro t ht
    have l := Real.log_nonneg (show 1 ≤ t by linarith)
    have p : 0 < t := by linarith
    unfold tail
    positivity
  by_cases k : x ≤ 2
  · rw [cheap k]
    linarith only [a 5 le_rfl,k]
  by_cases h : 5 ≤ x
  · exact (high_price h).symm ▸ a x h
  unfold price splice
  rw [ite_eq_right k,ite_eq_left (le_of_not_ge h)]
  linarith only [a 5 le_rfl,h]

theorem cap_falls {x y : ℝ} (h : 0 ≤ x) (j : x ≤ y) (l : 0 < y) :
    price y ≤ price x := by
  have t : 0 ≤ fee y := by unfold fee; positivity
  linarith only [coupon x y y h j le_rfl l,mul_nonneg (sub_nonneg.mpr j) t]



end Wheel

end
end PrimeWindows.Brun.Pole.Gu
