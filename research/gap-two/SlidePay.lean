import SlideSix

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

variable {a : ℕ → ℝ} {c γ : ℝ}

/-- The stated margin is strict. No estimate on the hits is presumed. -/
theorem transfer (m : Motion a) (z : Tendsto a atTop (𝓝 0))
    (k : 0.05556 < c) (e : γ < 2*c-0.11112) :
    ∀ᶠ X : ℕ in atTop, c*(a X)^2 ≤ rate (a X) X →
      γ*(a X)^3*forecast X < (Soft.twins X).card := by
  have p : 0 < c := by linarith
  let η := (2*c-0.11112-γ)/c
  have d : 0 < η := div_pos (by linarith) p
  filter_upwards [near_zero m z d,hits_bound m,worksheet m,m.small,eventually_gt_atTop 1]
    with X g t y v x w
  have h := v.1
  rw [Quartic.rate,le_div_iff₀ y.1] at w
  have i := mul_lt_mul_of_pos_left g (by positivity : 0 < c*(a X)^2)
  rw [burden] at t
  have j : η*c = 2*c-0.11112-γ := div_mul_cancel₀ _ p.ne'
  linarith only [t.1,w,i,congrArg (fun b => b * (a X)^3 * forecast X) j]

theorem rejection (m : Motion a) (z : Tendsto a atTop (𝓝 0))
    (k : 0.05556 < c) (failure : ¬Shared.Goal) :
    ∀ᶠ X : ℕ in atTop, rate (a X) X < c*(a X)^2 := by
  by_contra h
  apply failure
  refine pass (a:=a) (z:=fun X => c*(a X)^2)
    ((vanishing m z k).mono fun _ r => ⟨r.1,r.2.1⟩) ?_
  rw [eventually_atTop] at h
  push Not at h
  exact h

theorem example_margin :
    ∀ᶠ X : ℕ in atTop, 0.0556/√(log X) ≤ rate (profile (1/4) X) X →
      0.0000799 * (profile (1/4) X)^3 * forecast X < (Soft.twins X).card := by
  have v := transfer (power_motion (by norm_num : (0:ℝ)<1/4) (by norm_num))
    (power_zero (by norm_num)) (by norm_num : (0.05556:ℝ)<0.0556)
    (by norm_num : (0.0000799:ℝ)<2*0.0556-0.11112)
  filter_upwards [v,eventually_gt_atTop 1] with X w x u
  have b := Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  apply w
  rwa [profile,←Real.rpow_mul_natCast b.le,
    show -(1/4:ℝ)*(↑(2:ℕ):ℝ) = -(1/2) by norm_num,
    Real.rpow_neg b.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv]

#print axioms transfer
#print axioms rejection
#print axioms example_margin
end
end GapTwo.Slide
