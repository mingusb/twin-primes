module
public import MathlibNt.Wu2004MeanValue.APWeightTransfer

@[expose] public section


/-!
# Reciprocal ninth-moment payment at the actual AP level

Only the explicitly named unweighted actual AP mass is an input to the
last theorem. The arbitrary-coefficient envelope and the divisor moment
are proved inputs, not extra analytic hypotheses.
-/

namespace Wu2004MeanValue

open Classical Finset
open scoped BigOperators
open MathlibNt.SieveTheory.Richert1969

noncomputable section

/-- One fixed divisor-moment constant works for every nonnegative error
sequence with the stated elementary modulus envelope. -/
theorem wu_weighted_sq_le_envelope :
    ∃ C₉ : ℝ, 0 < C₉ ∧ ∀ (x X : ℝ) (Q : ℕ) (E : ℕ → ℝ),
      2 ≤ x → (Q : ℝ) ≤ x → 0 ≤ X →
      (∀ d ∈ Icc 1 Q, 0 ≤ E d) →
      (∀ d ∈ Icc 1 Q, (d : ℝ) * E d ≤ X) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d * E d) ^ 2 ≤
        (C₉ * Real.log x ^ (9 : ℝ)) * (X * ∑ d ∈ Icc 1 Q, E d) := by
  obtain ⟨J, hJ, hmoment⟩ := lemma3NineOmegaMass_le_polylog
  refine ⟨J * 2 ^ (9 : ℝ), by positivity, ?_⟩
  intro x X Q E hx hQ hX hE henv
  let T := (Icc 1 Q).filter Squarefree
  have hT : ∀ d ∈ T, d ∈ Icc 1 Q := fun d hd => (mem_filter.mp hd).1
  have hc := weightedError_sq_le_lemma3Mass_mul_ordinary T
    (fun d => (3 : ℝ) ^ d.primeFactors.card) E X
    (fun d hd => (mem_Icc.mp (hT d hd)).1)
    (fun d hd => hE d (hT d hd)) (fun d hd => henv d (hT d hd))
  have heq : (∑ d ∈ T, ((3 : ℝ) ^ d.primeFactors.card) ^ 2 / d) =
      lemma3NineOmegaMass T := by
    unfold lemma3NineOmegaMass
    apply sum_congr rfl
    intro d _
    rw [pow_two, ← mul_pow]
    norm_num
  rw [heq] at hc
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogQ : Real.log (Q + 2 : ℝ) ≤ 2 * Real.log x := by
    calc
      _ ≤ Real.log (x * x) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have hm : lemma3NineOmegaMass T ≤
      (J * 2 ^ (9 : ℝ)) * Real.log x ^ (9 : ℝ) := by
    calc
      _ ≤ J * Real.log (Q + 2) ^ (9 : ℝ) := hmoment Q T
        (fun d hd => mem_range.mpr (by have := (mem_Icc.mp (hT d hd)).2; omega))
        (fun d hd => (mem_filter.mp hd).2)
      _ ≤ J * (2 * Real.log x) ^ (9 : ℝ) := by
        gcongr
        exact Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) Q; linarith)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hlog.le]; ring
  rw [wu_weighted_sum_eq_squarefree]
  calc
    threeOmegaErrorMass T E ^ 2 ≤
        lemma3NineOmegaMass T * (X * ∑ d ∈ T, E d) := hc
    _ ≤ ((J * 2 ^ (9 : ℝ)) * Real.log x ^ (9 : ℝ)) *
        (X * ∑ d ∈ T, E d) :=
      mul_le_mul_of_nonneg_right hm
        (mul_nonneg hX (sum_nonneg (fun d hd => hE d (hT d hd))))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hX
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun d hd _ => hE d hd)



end
end Wu2004MeanValue