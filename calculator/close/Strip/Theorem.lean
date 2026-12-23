import Strip.Square

/-! An unconditional dyadic upper bound for close two-prime products.
The smaller prime is in (X^(99/200), X^(1/2+η)]. All positive slack is
chosen before the interval is taken large. -/
namespace Strip
open Real Filter
open scoped Topology
noncomputable section

def rate (η : ℝ) := (8+η)/2 * ((1+5*η)*(price (1/2+η)+η)) + η

theorem price_limit : ContinuousAt rate 0 := by
  unfold rate price a
  fun_prop (disch := norm_num)

theorem rate_zero : rate 0 = 4*log (101/99) := by
  unfold rate
  simp only [add_zero,half_price]
  ring

theorem choose {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/10 ∧ rate η < 4*log (101/99)+ε := by
  have p : ∀ᶠ η in 𝓝[>] (0:ℝ), rate η < 4*log (101/99)+ε :=
    (price_limit.continuousWithinAt (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by rw [rate_zero]; linarith))
  have q : ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1/10 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  have r : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  exact (r.and (q.and p)).exists

theorem at_rate {η : ℝ} (p : 0 < η) (q : η < 1/10) :
    ∀ᶠ X : ℕ in atTop, ((rows X).card:ℝ) ≤ rate η * forecast X := by
  let δ := η/(4*(8+η))
  let b := 1/2+η
  have dl : 0 < δ := by unfold δ; positivity
  have ds : δ < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have room : δ < η/(2*(8+η)) := by
    unfold δ
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have lo : 1/2 < b := by unfold b; linarith
  have hi : b < 3/5 := by unfold b; linarith
  filter_upwards [sieve p lo hi dl ds,sharp p ds room,product_bound p lo hi,
    eventually_gt_atTop 1] with X h s t x
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have cp := positive_c₂
  refine h.trans ((add_le_add (mul_le_mul s t (products_nn X b) (by positivity))
    (le_refl _)).trans_eq ?_)
  unfold rate forecast b
  ring

theorem close_bound : Claim := by
  intro ε e
  obtain ⟨η,p,q,k⟩ := choose e
  filter_upwards [at_rate p q] with X h
  have cp := positive_c₂
  exact h.trans (mul_le_mul_of_nonneg_right k.le (by unfold forecast; positivity))

#print axioms close_bound
theorem explicit : ∀ᶠ X : ℕ in atTop,
    ((rows X).card:ℝ) ≤ 0.08000267 * forecast X := by
  have log : Real.log (101/99) < 0.02000066671 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.02000066671) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have e := close_bound (0.08000267 - 4 * Real.log (101/99)) (by linarith)
  rwa [add_sub_cancel] at e

#print axioms explicit

end
end Strip
