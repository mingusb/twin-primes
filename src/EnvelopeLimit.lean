import ExactThreshold
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Why the published uniform error in Theorem 7 of arXiv:2612.15815
does not by itself certify this sign. This is about the size of a majorant,
NOT a lower bound for the actual error, nor a limitation on other methods. -/
namespace EnvelopeLimit
open Real

/-- With L = log x and S = sum of F(q)/q for q <= x, divide the displayed
error scale by x/L. After taking logs the result is S + (η-δ/2) log L. -/
theorem ratio {L S δ η : ℝ} (l : 1 < L) :
    L ^ (-1 - δ/2 + η) * exp S / (1 / L) =
      exp (S + (η - δ/2) * log L) := by
  have v : 0 < L := by linarith
  rw [Real.rpow_def_of_pos v, one_div, div_inv_eq_mul, ← exp_add]
  rw [show exp (log L * (-1 - δ/2 + η) + S) * L =
    exp (log L * (-1 - δ/2 + η) + S) * exp (log L) by rw [exp_log v]]
  rw [← exp_add]
  congr 1
  ring

/-- The constraint on the majorant at y=2, y'=x works against making
the advertised bound small. The term at the prime 2 can only increase S. -/
theorem constraint {L S δ η E : ℝ} (l : 1 < L) (d : 0 ≤ δ)
    (h : δ * log (L / log 2) - E ≤ S) :
    η * log L - E ≤ S + (η - δ/2) * log L := by
  have a : 0 < log 2 := log_pos (by norm_num)
  have b : log (log 2) ≤ 0 := log_nonpos a.le (by linarith only [log_two_lt_d9])
  rw [log_div (by linarith) a.ne'] at h
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos d b,mul_nonneg d (log_pos l).le]

/-- The displayed allowance eventually exceeds ANY fixed multiple of x/L
for every admissible δ and S. Here L itself is log x. -/
theorem beyond (E η : ℝ) (e : 0 < η) (K : ℝ) :
    ∃ B : ℝ, ∀ L > B, ∀ S δ : ℝ, 0 ≤ δ → δ * log (L / log 2) - E ≤ S →
      K < L ^ (-1 - δ/2 + η) * exp S / (1 / L) := by
  refine ⟨max 1 (exp ((K+E)/η)),?_⟩
  intro L u S δ d h
  have l := lt_of_le_of_lt (le_max_left _ _) u
  have k := log_lt_log (exp_pos _) (lt_of_le_of_lt (le_max_right _ _) u)
  rw [log_exp,div_lt_iff₀ e] at k
  rw [ratio l]
  have a := constraint (η:=η) l d h
  exact lt_of_lt_of_le (by linarith only [a,k]) (add_one_le_exp _)

#print axioms ratio
#print axioms beyond
end EnvelopeLimit
