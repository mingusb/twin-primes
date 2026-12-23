import SlideRate

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

variable {a : ℕ → ℝ} {r c η : ℝ}

def profile (r : ℝ) (X : ℕ) := log X ^ (-r)

theorem power_zero (h : 0 < r) : Tendsto (profile r) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop h).comp logX

theorem power_motion (h : 0 < r) (l : r < 1/3) : Motion (profile r) := by
  constructor
  · filter_upwards [eventually_gt_atTop 1,(power_zero h).eventually (gt_mem_nhds zero_lt_one)]
      with X x t
    exact ⟨Real.rpow_pos_of_pos (log_pos (Nat.one_lt_cast.mpr x)) _,t.le⟩
  have v := (tendsto_rpow_atTop (by linarith : 0 < (-r)*3+1)).comp logX
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X x
  have b := Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  change log X ^ ((-r)*3+1) = (profile r X)^3 * log X
  rw [profile,Real.rpow_add b,Real.rpow_one,←Real.rpow_mul_natCast b.le]
  norm_num

theorem power_window (h : 0 < r) (l : r < 1/3) (k : 0.05556 < c) :
    ∀ᶠ X : ℕ in atTop, 0 < crowd (profile r X) X ∧
      rate (profile r X) X - c/(log X)^(2*r) <
        (Soft.twins X).card / crowd (profile r X) X ∧
      ((Soft.twins X).card:ℝ) / crowd (profile r X) X ≤ rate (profile r X) X := by
  filter_upwards [vanishing (power_motion h l) (power_zero h) k,eventually_gt_atTop 1] with X t x
  have b := Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  rw [show c/log X^(2*r) = c*(profile r X)^2 by
    unfold profile
    rw [←Real.rpow_mul_natCast b.le,show -r*(↑(2:ℕ):ℝ) = -(2*r) by push_cast;ring,
      Real.rpow_neg b.le,div_eq_mul_inv]]
  exact t

theorem pass {z : ℕ → ℝ}
    (b : ∀ᶠ X in atTop, 0 < crowd (a X) X ∧ rate (a X) X - z X <
      (Soft.twins X).card / crowd (a X) X)
    (g : ∀ N : ℕ, ∃ X ≥ N, z X ≤ rate (a X) X) : Shared.Goal := by
  obtain ⟨n,t⟩ := eventually_atTop.mp b
  intro N
  obtain ⟨X,x,w⟩ := g (N+n+1)
  obtain ⟨p,u⟩ := t X (by omega)
  rw [lt_div_iff₀ p] at u
  exact Screen.force (by omega) (lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr w) p.le) u)

theorem from_power (h : 0 < r) (l : r < 1/3) (k : 0.05556 < c)
    (g : ∀ N : ℕ, ∃ X ≥ N, c/(log X)^(2*r) ≤ rate (profile r X) X) : Shared.Goal :=
  pass ((power_window h l k).mono fun _ p => ⟨p.1,p.2.1⟩) g

theorem from_threshold (m : Motion a) (e : 0 < η) (h : η ≤ 1)
    (g : ∀ N : ℕ, ∃ X ≥ N, threshold (a X) η ≤ rate (a X) X) : Shared.Goal :=
  pass ((rate_bound m e h).mono fun _ p => ⟨p.1,p.2.1⟩) g

theorem fourth_root
    (g : ∀ N : ℕ, ∃ X ≥ N, 0.0556/√(log X) ≤ rate (profile (1/4) X) X) :
    Shared.Goal := by
  refine from_power (r:=1/4) (c:=0.0556) (by norm_num) (by norm_num) (by norm_num) ?_
  simpa only [show (2:ℝ)*(1/4)=1/2 by norm_num,Real.sqrt_eq_rpow] using g

#print axioms power_zero
#print axioms power_motion
#print axioms power_window
#print axioms pass
#print axioms from_power
#print axioms from_threshold
#print axioms fourth_root
end
end GapTwo.Slide
