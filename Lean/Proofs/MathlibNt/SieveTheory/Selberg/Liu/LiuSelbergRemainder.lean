module
public import MathlibNt.SieveTheory.Arithmetic.LiuSingularSeries
public import MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanWangDingSource

@[expose] public section


/-!
# Liu's lambda-pair Selberg remainder

This module represents the actual signed double sum in Liu's `eqn-r`.  Its
lambda coefficients are supported on divisors of the paper modulus at the
paper's `N^(1/4-epsilon/2)` cutoff.  Grouping pairs by their least common
multiple bounds the signed remainder by the already verified
`3^omega(d)` full-distribution majorant.
-/

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Filter Finset

/-- The support and size conditions on Liu's Selberg coefficients needed for
the remainder bound.  No normalization at `d = 1` is needed. -/
def LiuSelbergLambdaAdmissible
    (N : ℕ) (epsilon : ℝ) (lambda : ℕ → ℝ) : Prop :=
  (∀ d, lambda d ≠ 0 →
    d ∣ liuPaperQModulus N epsilon ∧ d ≤ paperQSourceCutoff N epsilon) ∧
  ∀ d, |lambda d| ≤ 1

/-- The finite source carrier forced by admissibility. -/
noncomputable def liuSelbergLambdaSourceCarrier
    (N : ℕ) (epsilon : ℝ) : Finset ℕ :=
  (liuPaperQModulus N epsilon).divisors.filter
    (fun d => d ≤ paperQSourceCutoff N epsilon)

theorem liuPaperQModulus_squarefree (N : ℕ) (epsilon : ℝ) :
    Squarefree (liuPaperQModulus N epsilon) := by
  rw [liuPaperQModulus_eq_paperQStyleModulus]
  exact paperQStyleModulus_squarefree N (paperQSourceCutoff N epsilon)

theorem mem_liuSelbergLambdaSourceCarrier {N d : ℕ} {epsilon : ℝ} :
    d ∈ liuSelbergLambdaSourceCarrier N epsilon ↔
      d ∣ liuPaperQModulus N epsilon ∧
        d ≤ paperQSourceCutoff N epsilon := by
  have hQ0 : liuPaperQModulus N epsilon ≠ 0 :=
    (liuPaperQModulus_squarefree N epsilon).ne_zero
  simp [liuSelbergLambdaSourceCarrier, Nat.mem_divisors, hQ0]


theorem LiuSelbergLambdaAdmissible.abs_le_one
    {N : ℕ} {epsilon : ℝ} {lambda : ℕ → ℝ}
    (hlambda : LiuSelbergLambdaAdmissible N epsilon lambda) (d : ℕ) :
    |lambda d| ≤ 1 :=
  hlambda.2 d




/-- The actual lambda-pair Selberg remainder from Liu's `eqn-r`, represented on
the finite carrier justified by `LiuSelbergLambdaAdmissible`. -/
noncomputable def liuSelbergRemainder
    (main : ℝ → ℝ) (N : ℕ) (epsilon : ℝ) (lambda : ℕ → ℝ) : ℝ :=
  ∑ d1 ∈ liuSelbergLambdaSourceCarrier N epsilon,
    ∑ d2 ∈ liuSelbergLambdaSourceCarrier N epsilon,
      lambda d1 * lambda d2 *
        liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
          (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))










/-- The elementary lcm-product inequality used in the source cutoff. -/
theorem liuSelberg_lcm_le_mul {d1 d2 : ℕ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    Nat.lcm d1 d2 ≤ d1 * d2 :=
  Nat.le_of_dvd (Nat.mul_pos hd1 hd2) (lcm_dvd_mul d1 d2)

/-- Multiplying two source-cutoff divisors doubles the exponent exactly. -/
theorem paperQSourceCutoff_mul_le_liuSourceDEpsilon
    (N d1 d2 : ℕ) (epsilon : ℝ) (hN : 1 ≤ N)
    (hd1 : d1 ≤ paperQSourceCutoff N epsilon)
    (hd2 : d2 ≤ paperQSourceCutoff N epsilon) :
    d1 * d2 ≤ liuSourceDEpsilon N epsilon := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpow : 0 ≤ (N : ℝ) ^ (1 / 4 - epsilon / 2 : ℝ) :=
    Real.rpow_nonneg (le_of_lt hNpos) _
  have hd1real :
      (d1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 - epsilon / 2 : ℝ) := by
    exact (by exact_mod_cast hd1 : (d1 : ℝ) ≤
      (paperQSourceCutoff N epsilon : ℝ)).trans
        (Nat.floor_le hpow)
  have hd2real :
      (d2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 - epsilon / 2 : ℝ) := by
    exact (by exact_mod_cast hd2 : (d2 : ℝ) ≤
      (paperQSourceCutoff N epsilon : ℝ)).trans
        (Nat.floor_le hpow)
  apply (Nat.le_floor_iff
    (Real.rpow_nonneg (le_of_lt hNpos) (1 / 2 - epsilon : ℝ))).mpr
  calc
    ((d1 * d2 : ℕ) : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by norm_num
    _ ≤ (N : ℝ) ^ (1 / 4 - epsilon / 2 : ℝ) *
        (N : ℝ) ^ (1 / 4 - epsilon / 2 : ℝ) :=
      mul_le_mul hd1real hd2real (Nat.cast_nonneg d2) hpow
    _ = (N : ℝ) ^ ((1 / 4 - epsilon / 2 : ℝ) +
        (1 / 4 - epsilon / 2 : ℝ)) :=
      (Real.rpow_add hNpos _ _).symm
    _ = (N : ℝ) ^ (1 / 2 - epsilon : ℝ) := by ring_nf

/-- Every pair in the source carrier has lcm inside Liu's `eqn-r` divisor
cutoff.  This records both `lcm ≤ d1*d2` and the doubled-exponent estimate. -/
theorem liuSelberg_lcm_le_sourceDEpsilon_of_mem_sourceCarrier
    {N d1 d2 : ℕ} {epsilon : ℝ} (hN : 1 ≤ N)
    (hd1 : d1 ∈ liuSelbergLambdaSourceCarrier N epsilon)
    (hd2 : d2 ∈ liuSelbergLambdaSourceCarrier N epsilon) :
    Nat.lcm d1 d2 ≤ liuSourceDEpsilon N epsilon := by
  have hQpos : 0 < liuPaperQModulus N epsilon :=
    Nat.pos_of_ne_zero (liuPaperQModulus_squarefree N epsilon).ne_zero
  have h1 := mem_liuSelbergLambdaSourceCarrier.mp hd1
  have h2 := mem_liuSelbergLambdaSourceCarrier.mp hd2
  exact (liuSelberg_lcm_le_mul
      (Nat.pos_of_dvd_of_pos h1.1 hQpos)
      (Nat.pos_of_dvd_of_pos h2.1 hQpos)).trans
    (paperQSourceCutoff_mul_le_liuSourceDEpsilon
      N d1 d2 epsilon hN h1.2 h2.2)

set_option maxHeartbeats 800000 in
/-- The actual signed lambda-pair remainder is bounded by Liu's exact
`3^omega(d)` full-distribution majorant. -/
theorem abs_liuSelbergRemainder_le_fullDistributionMajorant
    (main : ℝ → ℝ) (N : ℕ) (epsilon : ℝ) (lambda : ℕ → ℝ)
    (hN : 1 ≤ N)
    (hlambda : LiuSelbergLambdaAdmissible N epsilon lambda) :
    |liuSelbergRemainder main N epsilon lambda| ≤
      liuPaperQSourceFullDistributionMajorant main N epsilon := by
  classical
  have hQsq := liuPaperQModulus_squarefree N epsilon
  have hsubset :
      liuSelbergLambdaSourceCarrier N epsilon ⊆
        (liuPaperQModulus N epsilon).divisors := by
    intro d hd
    exact (Finset.mem_filter.mp hd).1
  unfold liuSelbergRemainder
  calc
    |∑ d1 ∈ liuSelbergLambdaSourceCarrier N epsilon,
        ∑ d2 ∈ liuSelbergLambdaSourceCarrier N epsilon,
          lambda d1 * lambda d2 *
            liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
              (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| ≤
        ∑ d1 ∈ liuSelbergLambdaSourceCarrier N epsilon,
          |∑ d2 ∈ liuSelbergLambdaSourceCarrier N epsilon,
            lambda d1 * lambda d2 *
              liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ liuSelbergLambdaSourceCarrier N epsilon,
          ∑ d2 ∈ liuSelbergLambdaSourceCarrier N epsilon,
            |lambda d1 * lambda d2 *
              liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| := by
      apply Finset.sum_le_sum
      intro d1 hd1
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ liuSelbergLambdaSourceCarrier N epsilon,
          ∑ d2 ∈ liuSelbergLambdaSourceCarrier N epsilon,
            if Nat.lcm d1 d2 ≤ liuSourceDEpsilon N epsilon then
              |liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|
            else 0 := by
      apply Finset.sum_le_sum
      intro d1 hd1
      apply Finset.sum_le_sum
      intro d2 hd2
      rw [if_pos (liuSelberg_lcm_le_sourceDEpsilon_of_mem_sourceCarrier
        hN hd1 hd2)]
      simp only [abs_mul]
      calc
        |lambda d1| * |lambda d2| *
            |liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
              (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| ≤
            1 * 1 *
              |liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| := by
          gcongr
          · exact hlambda.abs_le_one d1
          · exact hlambda.abs_le_one d2
        _ = |liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
              (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))| := by ring
    _ ≤ ∑ d1 ∈ liuSelbergLambdaSourceCarrier N epsilon,
          ∑ d2 ∈ (liuPaperQModulus N epsilon).divisors,
            if Nat.lcm d1 d2 ≤ liuSourceDEpsilon N epsilon then
              |liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|
            else 0 := by
      apply Finset.sum_le_sum
      intro d1 hd1
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro d2 hd2 hd2not
      split <;> positivity
    _ ≤ ∑ d1 ∈ (liuPaperQModulus N epsilon).divisors,
          ∑ d2 ∈ (liuPaperQModulus N epsilon).divisors,
            if Nat.lcm d1 d2 ≤ liuSourceDEpsilon N epsilon then
              |liuMainFullSum main N N (Nat.lcm d1 d2) (N % Nat.lcm d1 d2)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|
            else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro d1 hd1 hd1not
      apply Finset.sum_nonneg
      intro d2 hd2
      split <;> positivity
    _ = ∑ d ∈ (liuPaperQModulus N epsilon).divisors,
          (3 : ℝ) ^ d.primeFactors.card *
            (if d ≤ liuSourceDEpsilon N epsilon then
              |liuMainFullSum main N N d (N % d)
                (liuWeight N (liuSourceZ10 N) (liuSourceY3 N))|
            else 0) := by
      symm
      exact AnalyticNumberTheory.Sieve.lcmPairWeightedSum
        (liuPaperQModulus N epsilon) hQsq _
    _ = liuPaperQSourceFullDistributionMajorant main N epsilon := by
      unfold liuPaperQSourceFullDistributionMajorant
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hcut : d ≤ liuSourceDEpsilon N epsilon
      · simp [hcut]
      · simp [hcut]



end MathlibNt.SieveTheory.LiuWeight
