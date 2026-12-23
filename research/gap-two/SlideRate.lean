import SlideFloor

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
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open GapTwo.Linear (expected payoff depthAt weights)
noncomputable section

variable {a : ℕ → ℝ} {d : ℕ → ℝ} {η c : ℝ}

def burden (a : ℝ) := 0.11112*a^3
def threshold (a η : ℝ) := burden a / (gain a - η*a)

theorem hits_bound (m : Motion a) :
    ∀ᶠ X : ℕ in atTop, hits (a X) X - burden (a X)*forecast X < (Soft.twins X).card ∧
      ((Soft.twins X).card:ℝ) ≤ hits (a X) X := by
  filter_upwards [m.small,moving_upper m,eventually_ge_atTop 4] with X p g x
  rw [decompose p.1 p.2 x,burden]
  exact ⟨by linarith only [g],le_add_of_nonneg_right (Nat.cast_nonneg _)⟩

theorem amplify (m : Motion a) (t : ∀ᶠ X in atTop, 0 < d X ∧ d X*forecast X < crowd (a X) X) :
    ∀ᶠ X : ℕ in atTop, 0 < crowd (a X) X ∧
      rate (a X) X - burden (a X)/d X < (Soft.twins X).card / crowd (a X) X ∧
      ((Soft.twins X).card:ℝ) / crowd (a X) X ≤ rate (a X) X := by
  filter_upwards [m.small,t,hits_bound m,eventually_gt_atTop 1] with X z y w x
  have u := (mul_pos y.1 (Moving.positive x)).trans y.2
  have v := z.1
  have k : 0 < burden (a X) := by unfold burden;positivity
  have i : burden (a X)*forecast X ≤ burden (a X)/d X*crowd (a X) X := by
    rw [div_mul_eq_mul_div,le_div_iff₀ y.1]
    linarith only [mul_lt_mul_of_pos_left y.2 k]
  refine ⟨u,?_,div_le_div_of_nonneg_right w.2 u.le⟩
  rw [Quartic.rate,lt_div_iff₀ u,sub_mul,div_mul_cancel₀ _ u.ne']
  linarith only [i,w.1]

theorem rate_bound (m : Motion a) (e : 0 < η) (h : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, 0 < crowd (a X) X ∧
      rate (a X) X - threshold (a X) η < (Soft.twins X).card / crowd (a X) X ∧
      ((Soft.twins X).card:ℝ) / crowd (a X) X ≤ rate (a X) X := by
  refine amplify (d:=fun X => gain (a X) - η*a X) m ?_
  filter_upwards [m.small,lower m e] with X p b
  exact ⟨by linarith only [p.1,(band_gain p.1 p.2).1,mul_le_mul_of_nonneg_right h p.1.le],b⟩

theorem vanishing (m : Motion a) (z : Tendsto a atTop (𝓝 0)) (k : 0.05556 < c) :
    ∀ᶠ X : ℕ in atTop, 0 < crowd (a X) X ∧
      rate (a X) X - c*(a X)^2 < (Soft.twins X).card / crowd (a X) X ∧
      ((Soft.twins X).card:ℝ) / crowd (a X) X ≤ rate (a X) X := by
  have cp : 0 < c := by linarith
  let η := 2-0.11112/c
  have e : 0 < η := sub_pos.mpr ((div_lt_iff₀ cp).mpr (by linarith))
  have g : 2-η = 0.11112/c := by unfold η;ring
  have p : 0 < 2-η := by rw [g];positivity
  have i := amplify (d:=fun X => (2-η)*a X) m
    ((m.small.and (near_zero m z e)).mono fun _ r => ⟨mul_pos p r.1.1,r.2⟩)
  filter_upwards [i,m.small] with X r w
  have b := w.1
  rw [show c*(a X)^2 = burden (a X)/((2-η)*a X) by rw [burden,g];field_simp]
  exact r

#print axioms hits_bound
#print axioms amplify
#print axioms rate_bound
#print axioms vanishing
end
end GapTwo.Slide
