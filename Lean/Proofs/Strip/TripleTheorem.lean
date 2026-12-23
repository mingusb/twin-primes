module
public import Strip.TripleMass

@[expose] public section


/-! Unconditional upper bound at the half level of distribution. -/
namespace Strip.Triple
open Real Finset Filter Classical
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def rate (η : ℝ) := (8+η)/2 * ((1+5*η)*(estimate η)) + η

theorem price_limit : ContinuousAt rate 0 := by
  unfold rate estimate
  fun_prop

theorem rate_zero : rate 0 = 4*mass := by
  unfold rate estimate
  ring

theorem slack {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/10 ∧ rate η < 4*mass+ε := by
  have p : ∀ᶠ η in 𝓝[>] (0:ℝ), rate η < 4*mass+ε :=
    (price_limit.continuousWithinAt (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by rw [rate_zero]; linarith))
  have q : ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1/10 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  have r : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  exact (r.and (q.and p)).exists

theorem at_rate {η : ℝ} (p : 0 < η) (_q : η < 1/10) :
    ∀ᶠ X : ℕ in atTop, ((target X).card:ℝ) ≤ rate η * forecast X := by
  let δ := η/(4*(8+η))
  have dl : 0 < δ := by unfold δ; positivity
  have ds : δ < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have room : δ < η/(2*(8+η)) := by
    unfold δ
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  filter_upwards [Packet.sieve p ready cover (clean dl ds) dl ds,
    sharp p ds room,Packet.products_upper p ready,total_upper p,
    eventually_gt_atTop 1] with X h s tu v x
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have cp := positive_c₂
  have t := tu.trans (mul_le_mul_of_nonneg_left v (by positivity))
  refine h.trans ((add_le_add (mul_le_mul s t (Packet.products_nn X grouped) (by positivity))
    (le_refl _)).trans_eq ?_)
  unfold rate forecast
  ring

theorem upper : Bound (4 * mass) := by
  intro ε e
  obtain ⟨η,p,q,k⟩ := slack e
  filter_upwards [at_rate p q] with X h
  have cp := positive_c₂
  exact h.trans (mul_le_mul_of_nonneg_right k.le (by unfold forecast; positivity))

#print axioms upper
end
end Strip.Triple
