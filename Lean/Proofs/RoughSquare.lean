module
public import Starter
public import AllTriples

@[expose] public section


/-! The Selberg square used for the triple estimate is one on every
rough start, not only on prime starts. This extension lets us charge
the same packets against both tests in one and the same window. -/
namespace GapTwo.Left
open Strip Strip.Survivor.Ordinary Finset Real Filter Classical
open scoped Topology
noncomputable section

variable {δ r : ℝ} {t X n : ℕ}


theorem threshold (ur : r ≤ 1) (x : 1 ≤ X)
    (p : pass (auxSize X r) n) : (2*(X:ℝ))^(r*(3/11)) < n.minFac := by
  have a : (X:ℝ)^r ≤ auxSize X r := by
    have v := Nat.lt_floor_add_one ((X:ℝ)^r)
    simpa [auxSize,height] using v.le
  have b : (2*(X:ℝ))^r ≤ 2*(auxSize X r:ℝ)+2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h : (2:ℝ)^r ≤ 2 := (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) ur).trans_eq (Real.rpow_one _)
    linarith only [mul_le_mul h a (by positivity) (by norm_num)]
  have u : (2*(auxSize X r:ℝ)+2)^3 < (n.minFac:ℝ)^11 := by exact_mod_cast p
  have s := (pow_le_pow_left₀ (by positivity) b 3).trans_lt u
  by_contra! w
  have v := pow_le_pow_left₀ (Nat.cast_nonneg _) w 11
  rw [← Real.rpow_mul_natCast (by positivity),
    show r*(3/11)*((11:ℕ):ℝ)=r*((3:ℕ):ℝ) by ring,
    Real.rpow_mul_natCast (by positivity)] at v
  exact s.not_ge v



#print axioms threshold
end
end GapTwo.Left
