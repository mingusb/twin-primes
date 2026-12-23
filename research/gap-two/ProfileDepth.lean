import ProfileAssign

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- Number of adjacent constraints enforced by the comparison. -/
def depth (X : ℕ) := ⌈4 * log (Drift.scale X)⌉₊

theorem goes : Tendsto depth atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(Real.tendsto_log_atTop.comp Drift.scale_limit).eventually
      (eventually_ge_atTop (n:ℝ))] with X w
  change (n:ℝ) ≤ log (Drift.scale X) at w
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact le_trans (by linarith) (Nat.le_ceil _)

theorem cutoff : ∀ᶠ X : ℕ in atTop, Drift.scale X ^ 2 ≤ (2:ℝ)^depth X := by
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop 1)] with X h
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  have e : 4 * log (Drift.scale X) ≤ depth X := Nat.le_ceil _
  have p : 0 ≤ (depth X:ℝ) := by positivity
  norm_num
  linarith only [e,p,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le p]

theorem affordable {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, Drift.scale X ^ (depth X + 2) ≤ exp (δ * Drift.scale X) := by
  filter_upwards [(Real.tendsto_log_atTop.comp Drift.scale_limit).eventually
    (eventually_ge_atTop (42/δ)),Drift.scale_limit.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp Drift.scale_limit).eventually (eventually_ge_atTop 1)]
    with X v h t
  let L := Drift.scale X
  let z := log L
  change 42/δ ≤ z at v
  change 1 ≤ z at t
  have j : 0 ≤ z := by linarith
  have e : (depth X:ℝ) < 4*z+1 := Nat.ceil_lt_add_one (by positivity)
  have b : z^3/6 ≤ L := by
    have g := Real.pow_div_factorial_le_exp z j 3
    rw [show exp z = L from Real.exp_log (by unfold L;linarith only [h])] at g
    norm_num at g
    exact g
  have q : ((depth X:ℝ)+2)*z ≤ δ*L := calc
    _ ≤ (7*z)*z := mul_le_mul_of_nonneg_right (by linarith) j
    _ ≤ δ*(z^3/6) := by
      have w := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp v) (sq_nonneg z)
      linarith only [w]
    _ ≤ _ := mul_le_mul_of_nonneg_left b p.le
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat]
  exact q

theorem thin {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, Drift.scale X ^ (depth X+2) ≤ log (X:ℝ)^δ := by
  filter_upwards [affordable p,eventually_gt_atTop 1] with X a x
  rw [Real.rpow_def_of_pos (Real.log_pos (by exact_mod_cast x)),mul_comm]
  exact a

#print axioms goes
#print axioms cutoff
#print axioms affordable
#print axioms thin
end
end GapTwo.Profile
