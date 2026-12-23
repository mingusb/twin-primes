module
public import WheelOdd

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

theorem dev6 {x : ℝ} (hx : 0 < x) :
    -3*x^2/24 ≤ hsum 6 x - 1/3*(log 2 + log 3/2 - log x) ∧
    hsum 6 x - 1/3*(log 2 + log 3/2 - log x) ≤ 1*x^2/24 := by
  have a := odd_error hx
  have b := odd_error (show 0 < 3*x by positivity)
  rw [Real.log_mul (by norm_num : (0:ℝ) ≠ 3).symm hx.ne'] at b
  have e := remove_factor (M:=2) (p:=3) (by decide) (by decide) hx
  norm_num only [Nat.cast_ofNat,Nat.reduceMul] at e
  rw [e]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem dev30 {x : ℝ} (hx : 0 < x) :
    -8*x^2/24 ≤ hsum 30 x - 4/15*(log 2 + log 3/2 + log 5/4 - log x) ∧
    hsum 30 x - 4/15*(log 2 + log 3/2 + log 5/4 - log x) ≤ 16*x^2/24 := by
  have a := dev6 hx
  have b := dev6 (show 0 < 5*x by positivity)
  rw [Real.log_mul (by norm_num : (0:ℝ) ≠ 5).symm hx.ne'] at b
  have e := remove_factor (M:=6) (p:=5) (by decide) (by decide) hx
  norm_num only [Nat.cast_ofNat,Nat.reduceMul] at e
  rw [e]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem dev210 {x : ℝ} (hx : 0 < x) :
    -120*x^2/24 ≤ hsum 210 x - 8/35*(log 2 + log 3/2 + log 5/4 + log 7/6 - log x) ∧
    hsum 210 x - 8/35*(log 2 + log 3/2 + log 5/4 + log 7/6 - log x) ≤ 72*x^2/24 := by
  have a := dev30 hx
  have b := dev30 (show 0 < 7*x by positivity)
  rw [Real.log_mul (by norm_num : (0:ℝ) ≠ 7).symm hx.ne'] at b
  have e := remove_factor (M:=30) (p:=7) (by decide) (by decide) hx
  norm_num only [Nat.cast_ofNat,Nat.reduceMul] at e
  rw [e]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem empty_res (x : ℝ) : res ∅ x = hsum 210 x - D*(A-log x) := by
  unfold res H hsum
  simp_rw [sameSeries]
  simp

theorem tiny {x : ℝ} (hx : 0 < x) (small : x ≤ 0.029) :
    |res ∅ x| ≤ 0.145 * x := by
  rw [empty_res,D,A]
  have h := dev210 hx
  rw [abs_le]
  constructor <;> nlinarith only [h.1,h.2,mul_le_mul_of_nonneg_right small hx.le,hx]


end Wheel

end
end PrimeWindows.Brun.Pole.Gu
