module
public import MathlibNt.Wu2004MeanValue.PrincipalMaximal
public import MathlibNt.SieveTheory.LiuPanPrincipalRemainder

@[expose] public section


/-!
# The complete induced-principal contribution in Wu's weighted norm

The prime count removes primes dividing the modulus. The frozen elementary
deletion bound and weighted reciprocal-totient estimate pay for this removal,
uniformly even over modulus-dependent coefficient and endpoint choices.
No nonprincipal-character estimate is asserted here.
-/

namespace Wu2004MeanValue

open Classical Finset Filter
open scoped BigOperators Topology ArithmeticFunction
open AnalyticNumberTheory.Sieve AnalyticNumberTheory.LargeSieve

noncomputable section

def coprimePrincipalSum (S : Finset ℕ) (f r : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ S, f m * (PanPrincipal.coprimePrimeCount ⌊r m⌋₊ d - wuLi (r m))

theorem coprimePrincipalSum_sub_core_le (S : Finset ℕ) (f r : ℕ → ℝ)
    (d : ℕ) (F : ℝ) (hd : 0 < d) (hF : 0 ≤ F)
    (hf : ∀ m ∈ S, |f m| ≤ F) :
    |coprimePrincipalSum S f r d - ∑ m ∈ S, f m * principalError (r m)| ≤
      F * S.card * d.primeFactors.card := by
  have heq : coprimePrincipalSum S f r d -
      ∑ m ∈ S, f m * principalError (r m) =
      ∑ m ∈ S, f m *
        (PanPrincipal.coprimePrimeCount ⌊r m⌋₊ d - PanPrincipal.primeCount ⌊r m⌋₊) := by
    simp only [coprimePrincipalSum, principalError, realPrimeCount, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    ring
  rw [heq]
  calc
    _ ≤ ∑ m ∈ S, |f m *
        (PanPrincipal.coprimePrimeCount ⌊r m⌋₊ d - PanPrincipal.primeCount ⌊r m⌋₊)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ S, F * (d.primeFactors.card : ℝ) := by
      apply sum_le_sum
      intro m hm
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (hf m hm)
        (PanPrincipal.abs_primeCount_sub_coprimePrimeCount_le _ d hd)
        (abs_nonneg _) hF
    _ = _ := by simp; ring


def wuModulusWeight (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ d.primeFactors.card

theorem wuModulusWeight_nonneg (d : ℕ) : 0 ≤ wuModulusWeight d := by
  unfold wuModulusWeight
  positivity

/-- The exact source weight, not an unweighted replacement. -/
theorem wu_reciprocal_totient_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ x →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d / Nat.totient d) ≤
        C * Real.log x ^ (6 : ℝ) := by
  obtain ⟨J, hJ, hsum⟩ := panMainTotientWeightedSum_le_polylog
  refine ⟨J * (2 : ℝ) ^ (6 : ℝ), by positivity, ?_⟩
  intro x hx Q hQ
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogs : Real.log (Q + 2 : ℝ) ≤ 2 * Real.log x := by
    calc
      _ ≤ Real.log (x * x) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul hx0.ne' hx0.ne']; ring
  calc
    _ ≤ panMainTotientWeightedSum Q := by
      change (∑ d ∈ Icc 1 Q, wuModulusWeight d / Nat.totient d) ≤
        ∑ d ∈ range (Q + 1), wuModulusWeight d / Nat.totient d
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)
      · intro d _ _
        exact div_nonneg (wuModulusWeight_nonneg d) (by positivity)
    _ ≤ J * Real.log (Q + 2) ^ (6 : ℝ) := hsum Q
    _ ≤ J * (2 * Real.log x) ^ (6 : ℝ) := by
      gcongr
      exact Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) Q; linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hlog0.le]; ring



end
end Wu2004MeanValue