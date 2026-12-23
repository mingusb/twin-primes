module
public import Strip.TripleTheorem

@[expose] public section

/-! Transform the bound to a positive series on [0, 1/4]. -/
namespace Strip.Triple
open Real Finset Filter Classical
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def z (t : ℝ) := (1-3*t)/(1-t)
def speed (t : ℝ) := -2/(1-t)^2
def profile (x : ℝ) := log ((1+x)/(1-x))/(1-x)

theorem z_range {t : ℝ} (h : t ∈ Set.Icc L H) : z t ∈ Set.Icc (0:ℝ) (1/4) := by
  obtain ⟨l,u⟩ := h
  unfold L at l
  unfold H at u
  have s : 0 < 1-t := by linarith
  exact ⟨div_nonneg (by linarith) s.le,(div_le_iff₀ s).mpr (by linarith)⟩

theorem z_velocity {t : ℝ} (h : t ∈ Set.Icc L H) : HasDerivAt z (speed t) t := by
  have u := h.2
  unfold H at u
  have s : 1-t ≠ 0 := by linarith
  unfold z speed
  have k := (((hasDerivAt_id' t).const_mul (3:ℝ)).const_sub (1:ℝ)).div
    ((hasDerivAt_id' t).const_sub (1:ℝ)) s
  convert k using 1
  all_goals first | rfl | ring

theorem profile_ct : ContinuousOn profile (Set.Icc (0:ℝ) (1/4)) := by
  intro x h
  have u : 0 < 1-x := by linarith [h.2]
  have l : 0 < 1+x := by linarith [h.1]
  apply ContinuousAt.continuousWithinAt
  unfold profile
  fun_prop (disch := positivity)

theorem profile_eq {t : ℝ} (h : t ∈ Set.Icc L H) :
    -(charge t / t) = (profile ∘ z) t * speed t := by
  obtain ⟨l,u⟩ := h
  unfold L at l
  unfold H at u
  have t0 : 0 < t := by linarith
  have s : 0 < 1-t := by linarith
  have f : 0 < 1-2*t := by linarith
  have n : 1-z t = 2*t/(1-t) := by unfold z;field_simp;ring
  have eq : (1+z t)/(1-z t)=(1-2*t)/t := by
    rw [n]
    unfold z
    field_simp
    ring
  rw [Function.comp_apply,profile,eq,n,Real.log_div f.ne' t0.ne',speed,charge]
  field_simp

theorem converted : mass = ∫ x in (0:ℝ)..1/4, profile x := by
  have le : L ≤ H := by norm_num [L,H]
  have d : ∀ t ∈ Set.uIcc L H, HasDerivAt z (speed t) t := by
    rw [Set.uIcc_of_le le]
    exact fun _ h => z_velocity h
  have c : ContinuousOn speed (Set.uIcc L H) := by
    rw [Set.uIcc_of_le le]
    intro t ht
    have u := ht.2
    unfold H at u
    have k : 0 < 1-t := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold speed
    fun_prop (disch := positivity)
  have g : ContinuousOn profile (z '' Set.uIcc L H) := by
    rw [Set.uIcc_of_le le]
    apply profile_ct.mono
    rintro _ ⟨t,h,rfl⟩
    exact z_range h
  have e := intervalIntegral.integral_comp_mul_deriv' d c g
  rw [show z L = 1/4 by norm_num [z,L],show z H = 0 by norm_num [z,H]] at e
  conv_rhs at e => rw [intervalIntegral.integral_symm]
  apply neg_injective
  unfold mass
  rw [←intervalIntegral.integral_neg,←e]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le le]
  exact fun _ h => profile_eq h

#print axioms converted
end
end Strip.Triple
