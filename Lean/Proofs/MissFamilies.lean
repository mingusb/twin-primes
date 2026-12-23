module
public import CofactorCount
public import QuadCover
public import DriftCenter

@[expose] public section


/-! For fixed j, write p+2 = 3^j q m. In each family q is fixed.
Roughness forces 1 ≤ Ω(m) ≤ 4, and separates all the families
indexed by a fixed finite set of distinct primes once X is large. -/
namespace GapTwo.Miss
open Strip Strip.Triple GapTwo.Left GapTwo.Cof Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def band (X j : ℕ) := (primes X).filter fun p =>
  j+2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ j+5

variable {X j q r p : ℕ}


theorem quotient {m : ℕ} (u : 2 ≤ m) (v : m ≤ Y X)
    (l : (Y X:ℝ)^(0.218:ℝ) < m.minFac) : 1 ≤ cardFactors m ∧ cardFactors m ≤ 4 := by
  have y := yp X
  have t := (Real.rpow_le_rpow_of_exponent_le y.le
    (by norm_num : (1:ℝ)/5 ≤ 0.218)).trans_lt l
  have a := pow_lt_pow_left₀ t (by positivity) (by norm_num : (5:ℕ)≠0)
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/5*((5:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at a
  have h : Y X < m.minFac^5 := by exact_mod_cast a
  exact ⟨cardFactors_pos_iff_one_lt.mpr u,Nat.le_of_lt_succ
    (Joint.countLimit u (v.trans_lt h))⟩



end
end GapTwo.Miss
