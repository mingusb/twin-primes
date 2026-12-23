import CrossCharge

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

/-- Only the degree-m part has to be transferred. The cost of all
higher terms is at most twice the new rate times the deficit. -/
theorem use_both {s : ℕ → ℕ → ℕ} (h : supply s) (d : ℕ) {a b v z : ℝ}
    (p : 0 < a) (q : 0 < b)
    (u : z < Paired.threshold (2*d+1) a (transfer (2*d+1) a b v)) :
    ∀ᶠ X : ℕ in atTop, dropAt (sample X (s X)) (2*d+1) (b/Drift.scale X) ≤ v*forecast X →
    z * resolution X < omitted X (s X) (2*d+1) (a/Drift.scale X) := by
  let m := 2*d+1
  let w := transfer m a b v
  unfold Paired.threshold bonus at u
  rcases le_total (0.34325*Chen.term m a m - a*w) 0 with g|g
  · rw [max_eq_left g,add_zero] at u
    filter_upwards [common_bound h d p u] with X l
    exact fun _ => l
  rw [max_eq_right g] at u
  obtain ⟨c,l,t⟩ := exists_between u
  have i : c+a*w < 0.34325*generator m a := by rw [coefficient];linarith only [t]
  have D := ((((tendsto_const_nhds (x:=a)).div_atTop Drift.scale_limit).const_mul 2).const_add 1).mul_const z
  rw [mul_zero,add_zero,one_mul] at D
  filter_upwards [limit_bound h d p i, D.eventually (gt_mem_nhds l),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),
    long.eventually (eventually_gt_atTop 0)] with X V K L R
  intro r
  have j := transferred p q d X _ L r
  rw [Paired.adjust _ (by omega)] at V
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+2*(a/Drift.scale X) by positivity)
  rw [←mul_assoc]
  refine (mul_lt_mul_of_pos_right K R).trans ?_
  unfold omitted at *
  unfold w m at *
  linarith only [V,j]

theorem lower_count {s : ℕ → ℕ → ℕ} (h : supply s) (d : ℕ) {a b v z y : ℝ}
    (p : 0 < a) (q : 0 < b)
    (u : y+z < Paired.threshold (2*d+1) a (transfer (2*d+1) a b v)) :
    ∀ᶠ X : ℕ in atTop,
    -extrapolate (sample X (s X)) (2*d+1) (a/Drift.scale X) ≤ z*resolution X →
    dropAt (sample X (s X)) (2*d+1) (b/Drift.scale X) ≤ v*forecast X →
    y * resolution X < bin X (s X) 0 := by
  filter_upwards [use_both h d p q u] with X f
  intro k r
  have w := f r
  rw [omitted] at w
  linarith only [k,w]

theorem actual (d : ℕ) {a b v z y : ℝ} (p : 0 < a) (q : 0 < b)
    (u : y+z < Paired.threshold (2*d+1) a (transfer (2*d+1) a b v)) :
    ∀ᶠ X : ℕ in atTop,
    -Lift.estimate (2*d+1) (a/Drift.scale X) X ≤ z*resolution X →
    dropAt (fun r => Soft.mass r X) (2*d+1) (b/Drift.scale X) ≤ v*forecast X →
    y * resolution X < (Soft.twins X).card := by
  filter_upwards [lower_count real_supply d p q u] with X h
  intro k r
  exact (h k r).trans_eq (by exact_mod_cast bin_zero X)

#print axioms use_both
#print axioms lower_count
#print axioms actual
end
end GapTwo.Cross
