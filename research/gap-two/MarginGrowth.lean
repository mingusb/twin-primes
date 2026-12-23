import MarginTest

/-! A dyadic interval passing the prescribed comparison must eventually
contain more twin starts than any fixed sublinear power of its length. -/
namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open scoped Topology
noncomputable section

theorem hurdle_gt_power {s A : ℝ} (h : s < 1) (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, A * (X:ℝ)^s < hurdle X := by
  let α := (1-s)/8
  have pa : 0 < α := by unfold α; linarith
  have hi : s + α * ((4:ℕ):ℝ) < 1 := by unfold α; norm_num; linarith
  have t : Tendsto (fun X : ℕ => log (X:ℝ) / (X:ℝ)^α) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop pa).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have c := positive_c₂
  filter_upwards [power_gap (C:=A*6400/(2*c₂)) hi, eventually_gt_atTop 1,
      Drift.scale_limit.eventually (eventually_gt_atTop 0),
      t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with X d x e g
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have lx := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have q : log (X:ℝ) < (X:ℝ)^α := (div_lt_one (by positivity)).mp g
  have v : Drift.scale X < (X:ℝ)^α :=
    lt_trans (show log (log (X:ℝ)) < log (X:ℝ) by
      linarith only [Real.log_le_sub_one_of_pos lx]) q
  have u : (log (X:ℝ))^2 * (Drift.scale X)^2 < ((X:ℝ)^α)^4 := by
    calc
      _ < ((X:ℝ)^α)^2 * ((X:ℝ)^α)^2 :=
        mul_lt_mul_of_pos_of_nonneg' (pow_lt_pow_left₀ q lx.le (by decide))
          (pow_lt_pow_left₀ v e.le (by decide : (2:ℕ) ≠ 0)).le (by positivity) (by positivity)
      _ = _ := by ring
  rw [Real.rpow_one,Real.rpow_add xp,Real.rpow_mul_natCast xp.le] at d
  unfold hurdle forecast
  have w := mul_lt_mul_of_pos_left u (by positivity : 0 < A*(X:ℝ)^s*6400)
  field_simp at d ⊢
  linarith only [w,d]

theorem pass_requires {s A : ℝ} (h : s < 1) (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, passes X → A * (X:ℝ)^s < ((Soft.twins X).card:ℝ) := by
  filter_upwards [hurdle_gt_power h ha, floor] with X v d
  exact fun p => v.trans (d.2.trans_lt ((pass_iff X).mp p))

theorem many_twins (w : arbitrarily passes) {s A : ℝ} (h : s < 1) (ha : 0 < A) :
    ∀ N : ℕ, ∃ X ≥ N, A * (X:ℝ)^s < ((Soft.twins X).card:ℝ) := by
  obtain ⟨k,g⟩ := eventually_atTop.mp (pass_requires h ha)
  intro N
  obtain ⟨X,x,t⟩ := w (max k N)
  exact ⟨X,(le_max_right _ _).trans x,g _ ((le_max_left _ _).trans x) t⟩

#print axioms hurdle_gt_power
#print axioms many_twins
end
end GapTwo.Moments
