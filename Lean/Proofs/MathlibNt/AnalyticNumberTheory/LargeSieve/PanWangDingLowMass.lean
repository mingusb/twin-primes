module
public import MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowCarrierCorrection

@[expose] public section


namespace AnalyticNumberTheory.LargeSieve.PanLow
open Classical Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem low_harmonic_le {N A₁ A₂ : ℕ} (hA : A₂ ≤ N) :
    (∑ a ∈ Ioc A₁ A₂, (a : ℝ)⁻¹) ≤ 1 + Real.log N := by
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (a : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        rcases mem_Ioc.mp ha with ⟨ha, hb⟩
        exact mem_Icc.mpr ⟨by omega, hb.trans hA⟩
      · intros; positivity
    _ = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log N


end
end AnalyticNumberTheory.LargeSieve.PanLow