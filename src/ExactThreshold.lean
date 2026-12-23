import CompositeRows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! The cutoff can vary with the interval. Only the excess is invariant. -/
namespace CompositeRows
open Finset
variable {k j X : ℕ}

theorem balance (hk : 2 ≤ k) (hj : 2 ≤ j) (hX : 1 ≤ X) :
    R k X + B k X + (L j X + C j X) = R j X + B j X + (L k X + C k X) := by
  rw [identity hk hX,identity hj hX]
  omega

theorem localThreshold (hk : 2 ≤ k) (hX : 1 ≤ X) (hc : 0 < C k X) :
    (A k X : ℝ) / C k X < (H k X : ℝ) / C k X ↔ 0 < T X := by
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast hc : (0:ℝ) < C k X),
      partition hk hX, Nat.cast_lt, Nat.lt_add_right_iff_pos]

/-- When H is positive, H-1 is the largest nonnegative integer strictly below H. -/
theorem lastAdmissible (hk : 2 ≤ k) (hX : 1 ≤ X) (hh : 0 < H k X) :
    A k X ≤ H k X - 1 ↔ 0 < T X := by
  rw [partition hk hX] at hh ⊢
  omega

/-- Disjoint dyadic intervals suffice. Each pair is assigned by its lower member. -/
theorem dyadic {depth : ℕ → ℕ} (h : ∀ j, 2 ≤ depth j) :
    PaperLib.Nat.TwinPrimeConjecture ↔
    ∀ b : ℕ, ∃ j ≥ b, L (depth j) (2^j) + C (depth j) (2^j) <
        R (depth j) (2^j) + B (depth j) (2^j) := by
  rw [TwinSpecification.unbounded]
  constructor
  · intro t b
    obtain ⟨p,hp,tw⟩ := t (2^b)
    let j := (p-1).log2
    have hp' : 1 < p := lt_of_le_of_lt (Nat.two_pow_pos b) hp
    have lo : 2^j ≤ p-1 := Nat.log2_self_le (by omega)
    have hi : p-1 < 2^(j+1) := Nat.lt_log2_self
    have bj := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (show 2^b < 2^(j+1) by omega)
    rw [pow_succ] at hi
    exact ⟨j, by omega, (strict (h j) (Nat.two_pow_pos j)).mpr ⟨p,by omega,by omega,tw⟩⟩
  intro t b
  obtain ⟨j,hb,v⟩ := t b
  obtain ⟨p,lo,_,tw⟩ := (strict (h j) (Nat.two_pow_pos j)).mp v
  exact ⟨p,hb.trans_lt ((Nat.lt_two_pow_self (n := j)).trans lo),tw⟩

#print axioms balance
#print axioms localThreshold
#print axioms lastAdmissible
#print axioms dyadic
end CompositeRows
