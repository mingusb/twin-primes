module
public import PoleRule

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

def Dominates (f F : ℝ → ℝ) := ∀ t : ℝ, 0 ≤ t →
  (∃ v, HasDerivAt F v t ∧ f t ≤ v) ∧ F t ≤ 0

namespace Dominates
variable {f g F G : ℝ → ℝ}

theorem add (h : Dominates f F) (k : Dominates g G) :
    Dominates (fun t => f t + g t) (fun t => F t + G t) := by
  intro t ht
  obtain ⟨⟨v,hf,af⟩,pf⟩ := h t ht
  obtain ⟨⟨w,hg,ag⟩,pg⟩ := k t ht
  exact ⟨⟨v+w,hf.add hg,add_le_add af ag⟩,add_nonpos pf pg⟩

theorem scale (h : Dominates f F) {c : ℝ} (hc : 0 ≤ c) :
    Dominates (fun t => c*f t) (fun t => c*F t) := by
  intro t ht
  obtain ⟨⟨v,hf,af⟩,pf⟩ := h t ht
  exact ⟨⟨c*v,hf.const_mul _,mul_le_mul_of_nonneg_left af hc⟩,
    mul_nonpos_of_nonneg_of_nonpos hc pf⟩

theorem integral (h : Dominates f F) {L : ℝ} (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc 0 L)) : (∫ t in (0:ℝ)..L, f t) ≤ -F 0 := by
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (deriv F t) t ∧ f t ≤ deriv F t := by
    obtain ⟨v,hv,le⟩ := (h t ht).1
    rw [hv.deriv]
    exact ⟨hv,le⟩
  have u := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := F)
    (g' := deriv F) hL (fun t ht => (d t ht.1).1.continuousAt.continuousWithinAt)
    (fun t ht => (d t ht.1.le).1.hasDerivWithinAt) hf.integrableOn_Icc
    (fun t ht => (d t ht.1.le).2)
  linarith only [u,(h L hL).2]
end Dominates

def v (U t : ℝ) := (U+t)⁻¹

theorem diff_v {U t : ℝ} (hU : 0 < U) (ht : 0 ≤ t) :
    HasDerivAt (v U) (-(v U t)^2) t := by
  convert ((hasDerivAt_id' t).const_add U).inv (by change U+t ≠ 0; positivity) using 1
  · rfl
  simp [v,div_eq_mul_inv]

theorem diff_pv {U t : ℝ} (hU : 0 < U) (ht : 0 ≤ t) {j : ℕ} (hj : 0 < j) :
    HasDerivAt (fun y => (v U y)^j) (-(j:ℝ)*(v U t)^j*v U t) t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  convert (diff_v hU ht).fun_pow (n+1) using 1
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

def majorant {j : ℕ} (p : Rule j) (a U t : ℝ) :=
  (-a) * exp (-t/a) * (v U t)^j * p.R (a*v U t)

theorem laplace {j : ℕ} (hj : 0 < j) (p : Rule j)
    {a U : ℝ} (ha : 0 < a) (hU : 0 < U) :
    Dominates (fun t => exp (-t/a)*(v U t)^j) (majorant p a U) := by
  intro t ht
  have hv : 0 < v U t := by unfold v; positivity
  have hx := mul_pos ha hv
  have hv' := (diff_v hU ht).const_mul a
  have hd := (p.deriv _ hx.le).comp t hv'
  have he := ((hasDerivAt_id' t).neg.div_const a).exp
  have hf := (((he.const_mul (-a)).mul (diff_pv hU ht hj)).mul hd)
  refine ⟨⟨_,hf,?_⟩,?_⟩
  · apply le_trans (le_mul_of_one_le_right (by positivity) (p.comparison _ hx.le))
    simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply]
    apply le_of_eq
    field_simp
  · unfold majorant
    have hr := p.pos _ hx.le
    apply mul_nonpos_of_nonpos_of_nonneg _ hr
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (exp_pos _).le)
      (pow_nonneg hv.le _)

#print axioms laplace

end
end PrimeWindows.Brun.Pole
