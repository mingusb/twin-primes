import ProfileBoundary

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def credit (m : ℕ) (t : ℝ) := 0.34325 * ((m+2:ℕ):ℝ) * fee m t 1

theorem target_step (k X : ℕ) :
    target X k * Drift.scale X = target X (k+1) * ((k+1:ℕ):ℝ) := by
  have u : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [target,target,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

theorem ordered (k : ℕ) : ∀ᶠ X : ℕ in atTop, request X k ≤ request X (k+1) := by
  filter_upwards [Drift.scale_limit.eventually (eventually_ge_atTop ((k+1:ℕ):ℝ)),
    eventually_gt_atTop 1] with X h x
  have t : 0 < Drift.scale X := by exact lt_of_lt_of_le (by positivity) h
  have f := Moving.positive x
  apply Nat.ceil_mono
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((k+1:ℕ):ℝ))
  rw [←target_step]
  exact mul_le_mul_of_nonneg_left h (by unfold target;positivity)

theorem saved {X m : ℕ} {a : ℝ} (l : 0 < Drift.scale X) :
    target X (m+1) * charge m (a/Drift.scale X) (assign m (m+2)) =
    credit m a * (resolution X / Drift.scale X) := by
  rw [credit,←mul_div_assoc,eq_div_iff l.ne',mul_right_comm,
    target_step, mul_right_comm (target _ _),pay (m:=m) l 1]
  ring

theorem adjust {X m : ℕ} (v : m+2 < depth X) (f : ℕ → ℝ)
    (w : request X (m+1) ≤ request X (m+2)) :
    (∑ k ∈ range (depth X), (trimmed X m k:ℝ)*f k) +
      (request X (m+1):ℝ)*f (m+2) = ∑ k ∈ range (depth X), (request X k:ℝ)*f k := by
  let g (i : ℕ) := if i = m+2 then (request X (m+1):ℝ)*f i else 0
  have c : ∑ i ∈ range (depth X), g i = (request X (m+1):ℝ)*f (m+2) := by
    unfold g
    rw [sum_ite_eq',if_pos (mem_range.mpr v)]
  rw [←c,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold trimmed g
  split
  next h =>
    subst i
    rw [Nat.cast_sub w]
    ring
  next => ring

#print axioms target_step
#print axioms ordered
#print axioms saved
#print axioms adjust
end
end GapTwo.Profile
