import CompositePositive

namespace GapTwo.Composite
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

/-- No asymptotic estimate for products of two primes is presumed. -/
theorem first_lower {s : ℕ → ℕ → ℕ} (S : supply s) {a b : ℝ} (p : 0 < a) (u : b < 0.34325 * full 0 a) :
    ∀ᶠ X : ℕ in atTop,
    a/Drift.scale X * ((bin X (s X) 0:ℝ)+bin X (s X) 1) + b*resolution X <
    (1+a/Drift.scale X)*sample X (s X) (a/Drift.scale X) - bin X (s X) 0 := by
  have q := ((((tendsto_const_nhds (x:=(0.34325:ℝ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat).mul (summation 0 a).tendsto_sum_nat))
  rw [sub_zero] at q
  obtain ⟨n,h⟩ := (q.eventually (lt_mem_nhds u)).exists
  let c := 0.34325 - 1/((n:ℝ)+1)
  have l : c < 0.34325 := sub_lt_self _ (by positivity)
  have w := (eventually_all_finset (range n)).mpr (fun i _ => S (i+1) (by omega) c l)
  filter_upwards [w,long.eventually (eventually_gt_atTop 0),
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X e r x
  refine lt_of_lt_of_le (add_lt_add_right ?_ _) (cost n X (s X) (by positivity))
  have v : b < c * account 0 a n := h
  refine (mul_lt_mul_of_pos_right v r).trans_le ?_
  rw [account,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro i f
  rw [convert_fee x, Nat.zero_add,Nat.add_comm 1 i]
  exact mul_le_mul_of_nonneg_left (e i f) (positive_penalty (by positivity) 0 _)

def drop (a : ℝ) (X : ℕ) :=
  Soft.mass (a/Drift.scale X) X - Soft.mass (a/Drift.scale X/2) X

theorem linear (x y T N r A B : ℝ)
    (p : 0 < r) (h : r*N+A < (1+r)*x-T)
    (e : (2+r)*y-(1+r)*x+B < T) :
    r*(N-T) + A + (1+r)*B < (1+r)*(2+r)*(x-y) := by
  linarith only [h,mul_lt_mul_of_pos_left e (by positivity : 0 < 1+r)]

theorem partners_table {s : ℕ → ℕ → ℕ} (S : supply s) {a b c : ℝ} (p : 0 < a) (u : b < 0.34325 * full 0 a)
    (v : c < 0.34325 * generator 1 a) :
    ∀ᶠ X : ℕ in atTop,
    a/Drift.scale X * bin X (s X) 1 + b*resolution X +
      (1+a/Drift.scale X)*(c*resolution X) <
    (1+a/Drift.scale X)*(2+a/Drift.scale X)*
      (sample X (s X) (a/Drift.scale X)-sample X (s X) (a/Drift.scale X/2)) := by
  filter_upwards [first_lower S p u,limit_bound S 0 p v,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h e l
  let r := a/Drift.scale X
  let x := sample X (s X) r
  let y := sample X (s X) (r/2)
  have t : (2+r)*y-(1+r)*x+c*resolution X < bin X (s X) 0 := by
    have j : joined (sample X (s X)) 1 r = (2+r)*y-(1+r)*x := by
      norm_num [joined,extrapolate,x,y]
      ring
    rw [←j]
    exact lt_sub_iff_add_lt'.mp e
  have w := linear _ _ _ _ _ _ _ (by positivity : 0 < r) h t
  rw [add_sub_cancel_left] at w
  exact w

theorem partners {a b c : ℝ} (p : 0 < a) (u : b < 0.34325 * full 0 a)
    (v : c < 0.34325 * generator 1 a) :
    ∀ᶠ X : ℕ in atTop,
    a/Drift.scale X * countAt X 1 + b*resolution X +
      (1+a/Drift.scale X)*(c*resolution X) <
    (1+a/Drift.scale X)*(2+a/Drift.scale X)*drop a X := by
  exact partners_table real_supply p u v

#print axioms first_lower
#print axioms partners_table
#print axioms linear
#print axioms partners
end
end GapTwo.Composite
