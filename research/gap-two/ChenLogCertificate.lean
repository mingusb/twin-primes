import ChenPolynomials

namespace GapTwo.Chen.Poly
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

set_option maxHeartbeats 900000

theorem compareLog (f g : ℝ → ℝ) (d : ∀ x, HasDerivAt f (g x) x)
    {t : ℝ} (a : 0 ≤ t) (h : ∀ y ∈ Set.Icc 0 t, 1 ≤ (1+y)*g y) :
    log (1+t) + f 0 ≤ f t := by
  let F := fun y : ℝ => f y - log (1+y)
  let G := fun y : ℝ => g y - (1+y)⁻¹
  have p (y : ℝ) (m : 0 ≤ y) : HasDerivAt F (G y) y := by
    have z := (Real.hasDerivAt_log (by linarith : (1+y) ≠ 0)).comp y
      ((hasDerivAt_id' y).const_add 1)
    convert (d y).sub z using 1 <;> try rfl
    simp [G]
  have b : MonotoneOn F (Set.Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f':=G)
    · exact fun x m => (p x m.1).continuousAt.continuousWithinAt
    · exact fun x m => (p x (interior_subset m).1).hasDerivWithinAt
    intro x m
    have e := interior_subset m
    exact sub_nonneg.mpr ((inv_le_iff_one_le_mul₀
      (by linarith [e.1] : 0 < 1+x)).mpr (by rw [mul_comm]; exact h x e))
  have u := b (Set.left_mem_Icc.mpr a) (Set.right_mem_Icc.mpr a) a
  simp only [F,add_zero,log_one,sub_zero] at u
  linarith

theorem upper_log {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) : log (1+t) ≤ (2+t)*ID t := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => (2+y)*ID y)
      (ID x + (2+x)*IDD x) x := by
    convert ((hasDerivAt_id' x).const_add 2).mul (diff_ID x) using 1 <;> try rfl
    ring
  have p := compareLog _ _ h a (by
    intro x m
    have v := m.1
    have w : 0 ≤ 1-x := by linarith [m.2]
    show 1 ≤ (1+x)*(ID x + (2+x)*IDD x)
    apply sub_nonneg.mp
    rw [show (1+x)*(ID x + (2+x)*IDD x)-1 =
      459989*x^6*(1-x)^4/7325360 + 14341*x^3*(1-x)^7/915670 by unfold ID IDD;ring]
    positivity)
  simpa [show ID 0 = 0 by norm_num [ID]] using p

theorem bound_JD {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) :
    (x+1/2)*I x ≤ (x+3)*(2-x)*JD x := by
  have w : 0 ≤ 1-x := by linarith
  apply sub_nonneg.mp
  rw [show (x+3)*(2-x)*JD x - (x+1/2)*I x =
    38029654650317*x^8*(1-x)^3/9167928311808000 + 131935368293*x^5*(1-x)^6/127332337664000 by unfold I JD;ring]
  positivity

#print axioms upper_log
#print axioms bound_JD
end
end GapTwo.Chen.Poly
