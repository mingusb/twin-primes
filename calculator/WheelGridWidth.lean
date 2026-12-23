import WheelGridSum
import WheelCells

namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

namespace Grid

def radius (i : ℕ) : ℝ := (width i : ℝ)/(B*S:ℝ)
theorem radius_pos (i : ℕ) : 0 ≤ radius i := by unfold radius; positivity

theorem casts {x y k : ℕ} (h : x-y ≤ k) : (x:ℝ) ≤ y + (k:ℝ) := by
  exact_mod_cast (show x ≤ y+k from by omega)

theorem enclosure {x : ℝ} (hx : 0.029 ≤ x) {i : ℕ}
    (u : point i ≤ 4-log x) (v : 4-log x ≤ point (i+1)) :
    |res ∅ x| ≤ radius i := by
  obtain ⟨l,h⟩ := both_costs hx u v
  have l' := casts (show 4500871226*35*250*B+8*10^10*(i+1)*B-
    (lhs i*S+32*10^10*250*B) ≤ width i from le_max_left _ _)
  have h' := casts (show rhs i*S+32*10^10*250*B-
    (4500871225*35*250*B+8*10^10*i*B) ≤ width i from le_max_right _ _)
  rw [empty_res,abs_le]
  have a := A_bounds.1
  unfold radius D
  unfold D at a
  norm_num only [val,B,S,point,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at l h l' h' u v ⊢
  constructor <;> linarith only [u,v,l,h,l',h',a]

theorem constant_test {i : ℕ} (k : ℕ) (h : 1000*width i ≤ k*left i*S) :
    radius i ≤ (k:ℝ)/1000*val (left i) := by
  have l := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at l
  unfold radius val
  have a := b0
  have b : 0 < (S:ℝ) := by norm_num [S]
  field_simp
  linarith only [l]

theorem root_test {i : ℕ} (k : ℕ) (h : (1000*width i)^2 ≤ (k*S)^2*left i*B) :
    radius i ≤ (k:ℝ)/1000*√(val (left i)) := by
  have l := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at l
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (vp _)]
  unfold radius val
  have a := b0
  have b : 0 < (S:ℝ) := by norm_num [S]
  field_simp
  linarith only [l]

end Grid

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
