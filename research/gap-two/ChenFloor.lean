import ChenInterval

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

theorem next_residue (m : ℕ) :
    Lift.residual m (m+1+1) = (2-1/2^m) * Lift.residual m (m+1) := by
  have e := Lift.shift m (m+1)
  rw [Lift.residual,pow_succ (2:ℝ) (m+1)] at e
  have q : (2:ℝ)^(m+1) / (2^(m+1)*2) = 1/2 := by field_simp
  rw [q,pow_succ] at e
  field_simp at e ⊢
  linarith only [e]

def floorPrice (m : ℕ) : ℝ :=
  0.171624 * (2-1/2^m) / ((m+1).factorial * (capacity m:ℝ))

theorem pair_payment (X m : ℕ) {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1/2) :
    penalty m r 1 * ((countAt X (m+1):ℝ)+countAt X (m+1+1)) ≤ debt m r X / gain m := by
  refine le_trans ?_ (actual m 2 X u)
  have k := mul_le_mul_of_nonneg_right (decreasing_penalty u b m (show 0 ≤ 1 by omega))
    (Nat.cast_nonneg (α:=ℝ) (countAt X (m+1)))
  simp only [payment,sum_range_succ,sum_range_zero,zero_add,tailCount,Nat.add_zero,mul_add]
  exact add_le_add k le_rfl

theorem fixed_floor (m : ℕ) : ∀ᶠ X : ℕ in atTop,
    floorPrice m * forecast X / Drift.scale X ≤ debt m (ratioRate X) X / gain m := by
  filter_upwards [consecutive (m+1),eventually_ge_atTop 16,Drift.scale_limit.eventually
    (eventually_gt_atTop 0)] with X q x l
  obtain ⟨u,b⟩ := half_rate x
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left q (positive_penalty u.le m 1)).trans
    (pair_payment X m u.le b))
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  have h : (0:ℝ) < (m+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_of_eq
  rw [penalty,next_residue,
    show Lift.residual m (m+1) = gain m / 2^tri m from (eq_div_iff (by positivity)).mpr (lead m)]
  rw [floorPrice,capacity,Nat.cast_pow,Nat.cast_ofNat,tri,pow_add (2:ℝ) (tri m) (m+1),
    ratioRate,pow_succ _ (m+1),div_pow,one_pow,mul_pow (2:ℝ) (Drift.scale X)]
  field_simp
  ring

theorem underestimate (d : ℕ) : ∀ᶠ X : ℕ in atTop,
    floorPrice (2*d+1) * forecast X / Drift.scale X ≤
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X := by
  filter_upwards [fixed_floor (2*d+1)] with X t
  rw [Lift.difference]
  exact t

#print axioms next_residue
#print axioms pair_payment
#print axioms fixed_floor
#print axioms underestimate
end
end GapTwo.Chen
