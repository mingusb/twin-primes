import LiftOptimal

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def degree (p : ℕ) := cardFactors (p+2)-1

def change (m : ℕ) (r : ℝ) (p : ℕ) :=
  if (p+2).Prime then (0:ℝ)
  else residual m (degree p) * r^(degree p) * (1-node (degree p))

theorem change_pos {m p : ℕ} {r : ℝ} (w : 0 ≤ r) :
    0 ≤ change m r p := by
  rw [change]
  split
  · exact le_rfl
  next h =>
    exact mul_nonneg (mul_nonneg (unit m (index h)).1 (pow_nonneg w _))
      (sub_nonneg.mpr (node_lt (index h)).le)

theorem change_shrinks (m : ℕ) (r : ℝ) (p : ℕ) :
    change m (r/2) p = change m r p * node (degree p) := by
  rw [change,change]
  split
  · ring
  rw [div_pow]
  unfold node
  ring

theorem first_bound {m p : ℕ} {r : ℝ} (w : 0 ≤ r) :
    change m (r/2) p ≤ node (m+1)*change m r p := by
  rw [change_shrinks,mul_comm (node _)]
  by_cases v : m+1 ≤ degree p
  · exact mul_le_mul_of_nonneg_left (node_mono v) (change_pos w)
  have z : change m r p = 0 := by
    rw [change]
    split
    · rfl
    next h =>
      rw [zero_after (show 0 < degree p from index h) (by omega)]
      ring
  rw [z,zero_mul,zero_mul]

theorem step_sum (d X : ℕ) (r : ℝ) :
    estimate (2*d+1) (r/2) X - estimate (2*d+1) r X =
      (∑ p ∈ primes X, change (2*d+1) r p) / gain (2*d+1) := by
  have h : debt (2*d+1) r X - debt (2*d+1) (r/2) X =
      ∑ p ∈ primes X, change (2*d+1) r p := by
    rw [debt,debt,←sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [change,degree]
    split
    · ring
    rw [div_pow,node]
    ring
  rw [←h,sub_div,←difference,←difference]
  ring

theorem consecutive {r : ℝ} (w : 0 ≤ r) (d X : ℕ) :
    estimate (2*d+1) r X ≤ estimate (2*d+1) (r/2) X ∧
    estimate (2*d+1) (r/2/2) X - estimate (2*d+1) (r/2) X ≤
      node (2*d+2) * (estimate (2*d+1) (r/2) X - estimate (2*d+1) r X) := by
  have u := zero_lt_one.trans_le (gain_ge (2*d+1))
  rw [←sub_nonneg,step_sum,step_sum,←mul_div_assoc,Finset.mul_sum]
  exact ⟨div_nonneg (sum_nonneg (fun _ _ => change_pos w)) u.le,
    div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => first_bound w)) u.le⟩

theorem exists_choice {r : ℝ} (w : 0 ≤ r) (d X : ℕ) :
    ∃ k, 2*d+2 ≤ k ∧ bracket k (estimate (2*d+1) r X)
      (estimate (2*d+1) (r/2) X) (estimate (2*d+1) (r/2/2) X) := by
  have q := consecutive w d X
  rcases lt_or_ge 0 (estimate (2*d+1) (r/2/2) X - estimate (2*d+1) (r/2) X) with v|v
  · exact locate v q.2
  have a := zero_lt_one.trans_le (gain_ge (2*d+1))
  have e := (consecutive (by positivity : 0 ≤ r/2) d X).1
  have t := le_antisymm v (sub_nonneg.mpr e)
  have y := t
  rw [step_sum,div_eq_zero_iff] at y
  have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => change_pos (by positivity : 0 ≤ r/2))).mp (y.resolve_right a.ne')
  have zero : ∑ p ∈ primes X, change (2*d+1) r p = 0 := by
    apply sum_eq_zero
    intro p hp
    have m := z p hp
    rw [change_shrinks] at m
    exact (mul_eq_zero.mp m).resolve_right (node_pos _).ne'
  refine ⟨2*d+2,le_rfl,?_⟩
  rw [bracket,t,step_sum,zero]
  simp

theorem dominates_fixed {r : ℝ} (p : 0 ≤ r) (d X : ℕ) :
    ∃ k, 2*d+2 ≤ k ∧ estimate (2*(d+1)+1) r X ≤ adaptive d k X r ∧
       adaptive d k X r ≤ ((Soft.twins X).card:ℝ) := by
  obtain ⟨k,l,g⟩ := exists_choice p d X
  rw [←ordinary]
  exact ⟨k,l,maximize (by omega) l g (by omega),valid p (by omega) d X⟩

#print axioms consecutive
#print axioms exists_choice
#print axioms dominates_fixed
end
end GapTwo.Lift
