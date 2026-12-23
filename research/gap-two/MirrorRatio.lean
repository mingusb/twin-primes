import MirrorScaleBound

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def share (D X : ℕ) := right D X / ((primes X).card * log D)
def scale (D : ℕ) := 2*c₂*total D / log D
def census (X : ℕ) := (primes X).card * log X / X
def adjust (D X : ℕ) := scale D / census X

theorem log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scale_limit : Tendsto scale atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := (3:ℝ))).div_atTop log_top)
  filter_upwards [eventually_ge_atTop 4] with D d
  have y := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < D) : (1:ℝ) < D)
  rw [Real.dist_eq,scale,div_sub' y.ne',mul_one,abs_div,abs_of_pos y]
  exact div_le_div_of_nonneg_right (scale_bound d) y.le

theorem census_limit : Tendsto census atTop (𝓝 1) := Ordinary.band_limit

theorem verified : ∀ᶠ X : ℕ in atTop, 0 < (primes X).card := by
  filter_upwards [census_limit.eventually (lt_mem_nhds zero_lt_one)] with X t
  by_contra n
  rw [census,Nat.eq_zero_of_not_pos n,Nat.cast_zero,zero_mul,zero_div] at t
  exact lt_irrefl _ t

theorem normalization {D X : ℕ} (x : 1 < X) (d : 1 < D) (w : 0 < (primes X).card) :
    (1-share D X) * forecast X = adjust D X * score D X / log X := by
  have u := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ) < X)
  have z := log_pos (Nat.one_lt_cast.mpr d : (1:ℝ) < D)
  have p : 0 < total D := lt_of_lt_of_le zero_lt_one (total_ge (by omega))
  have h : 0 < X := by omega
  unfold share forecast adjust scale score census
  field_simp

theorem adjust_limit {D : ℕ → ℕ} (d : Tendsto D atTop atTop) :
    Tendsto (fun X => adjust (D X) X) atTop (𝓝 1) := by
  have h := (scale_limit.comp d).div census_limit one_ne_zero
  rw [one_div_one] at h
  exact h

theorem adjust_upper {D : ℕ → ℕ} (d : Tendsto D atTop atTop) :
    Tendsto (fun X => adjust (D X) X * ((log X + log 3) / log X))
      atTop (𝓝 1) := by
  have t := ((tendsto_const_nhds (x:=log 3)).div_atTop log_top).const_add 1
  rw [add_zero] at t
  have h := (adjust_limit d).mul t
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with X x
  have u := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ) < X)
  rw [add_div,div_self u.ne']

#print axioms scale_limit
#print axioms normalization
#print axioms adjust_limit
#print axioms adjust_upper
end
end GapTwo.Mirror
