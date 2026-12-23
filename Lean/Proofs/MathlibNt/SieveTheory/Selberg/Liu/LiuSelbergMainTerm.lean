module
public import MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergRemainder
public import MathlibNt.SieveTheory.Liu.Weights.LiuWeightMainSum

@[expose] public section


/-!
# Liu's factored Selberg main term

This module separates the exact finite factorization of Liu's `M₁` from the two
analytic estimates needed to bound its factors.  The component bounds below are
transparent propositions; no Selberg or logarithmic-integral estimate is
asserted.
-/

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiuWeight

open Finset

noncomputable def liuSelbergReciprocalTotient : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else 1 / Nat.totient d
  map_zero' := by simp

lemma liuSelbergReciprocalTotient_isMultiplicative :
    liuSelbergReciprocalTotient.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [liuSelbergReciprocalTotient]
  · intro m n hm hn hmn
    simp [liuSelbergReciprocalTotient, hm, hn, Nat.totient_mul hmn, mul_comm]

/-- The quadratic Selberg coefficient factor on Liu's finite source carrier. -/
noncomputable def liuSelbergCoefficientFactor
    (N : ℕ) (epsilon : ℝ) (lambda : ℕ → ℝ) : ℝ :=
  ∑ d1 ∈ liuSelbergLambdaSourceCarrier N epsilon,
    ∑ d2 ∈ liuSelbergLambdaSourceCarrier N epsilon,
      lambda d1 * lambda d2 / Nat.totient (Nat.lcm d1 d2)

lemma prime_dvd_liuPaperQModulus
    {N p : ℕ} {epsilon : ℝ} (hp : p.Prime) :
    p ∣ liuPaperQModulus N epsilon ↔
      p ≤ paperQSourceCutoff N epsilon ∧ ¬p ∣ N := by
  rw [liuPaperQModulus_eq_paperQStyleModulus]
  exact prime_dvd_paperQStyleModulus hp

noncomputable def liuSelbergBoundingSieve
    (N : ℕ) (epsilon : ℝ) (hNeven : Even N) : BoundingSieve where
  support := ∅
  prodPrimes := liuPaperQModulus N epsilon
  prodPrimes_squarefree := liuPaperQModulus_squarefree N epsilon
  weights := fun _ => 0
  weights_nonneg := by intro n; simp
  totalMass := 0
  nu := liuSelbergReciprocalTotient
  nu_mult := liuSelbergReciprocalTotient_isMultiplicative
  nu_pos_of_prime := by
    intro p hp hpQ
    have hphi : 0 < (Nat.totient p : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr hp.pos)
    simpa [liuSelbergReciprocalTotient, hp.ne_zero, one_div] using (inv_pos.2 hphi)
  nu_lt_one_of_prime := by
    intro p hp hpQ
    have hpN : ¬p ∣ N := (prime_dvd_liuPaperQModulus (N := N) (epsilon := epsilon) hp).mp hpQ |>.2
    have hp_ne_two : p ≠ 2 := by
      intro hp_two
      exact hpN (hp_two.symm ▸ hNeven.two_dvd)
    have hp_gt_two : 2 < p := by
      exact lt_of_le_of_ne hp.two_le (by simpa using hp_ne_two.symm)
    have hphi_nat : 1 < Nat.totient p := by
      rw [Nat.totient_prime hp]
      omega
    have hphi : 1 < (Nat.totient p : ℝ) := by
      exact_mod_cast hphi_nat
    have hphi_pos : 0 < (Nat.totient p : ℝ) := by
      linarith
    simpa [liuSelbergReciprocalTotient, hp.ne_zero, one_div] using
      (inv_lt_one₀ hphi_pos).2 hphi

/-- Expanding the source carrier back to all divisors of the source modulus loses
only terms whose lambda coefficient vanishes off the source support. -/
theorem fullDivisors_quadraticSum_eq_liuSelbergCoefficientFactor_of_support
    {N : ℕ} {epsilon : ℝ} {lambda : ℕ → ℝ}
    (hlambda : ∀ d, lambda d ≠ 0 →
      d ∣ liuPaperQModulus N epsilon ∧ d ≤ paperQSourceCutoff N epsilon) :
    (liuPaperQModulus N epsilon).divisors.sum (fun d1 =>
      (liuPaperQModulus N epsilon).divisors.sum (fun d2 =>
        lambda d1 * lambda d2 / Nat.totient (Nat.lcm d1 d2))) =
      liuSelbergCoefficientFactor N epsilon lambda := by
  classical
  unfold liuSelbergCoefficientFactor liuSelbergLambdaSourceCarrier
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d1 hd1
  by_cases h1 : d1 ≤ paperQSourceCutoff N epsilon
  · simp only [h1, if_true]
    apply Finset.sum_congr rfl
    intro d2 hd2
    by_cases h2 : d2 ≤ paperQSourceCutoff N epsilon
    · simp [h2]
    · have hzero : lambda d2 = 0 := by
        by_contra hne
        exact h2 ((hlambda d2 hne).2)
      simp [h2, hzero]
  · have hzero : lambda d1 = 0 := by
      by_contra hne
      exact h1 ((hlambda d1 hne).2)
    simp [h1, hzero]

/-- The coefficient/diagonal-main-sum identity needs only source support, not
the separate absolute bound used by Liu's remainder estimate. -/
theorem liuSelbergCoefficientFactor_eq_mainSum_lambdaSquared_of_support
    {N : ℕ} {epsilon : ℝ} {lambda : ℕ → ℝ}
    (hNeven : Even N)
    (hlambda : ∀ d, lambda d ≠ 0 →
      d ∣ liuPaperQModulus N epsilon ∧ d ≤ paperQSourceCutoff N epsilon) :
    (liuSelbergBoundingSieve N epsilon hNeven).mainSum
        (BoundingSieve.lambdaSquared lambda) =
      liuSelbergCoefficientFactor N epsilon lambda := by
  let S := liuSelbergBoundingSieve N epsilon hNeven
  have hQpos : 0 < liuPaperQModulus N epsilon :=
    Nat.pos_of_ne_zero (liuPaperQModulus_squarefree N epsilon).ne_zero
  calc
    S.mainSum (BoundingSieve.lambdaSquared lambda) =
        ∑ d1 ∈ (liuPaperQModulus N epsilon).divisors,
          ∑ d2 ∈ (liuPaperQModulus N epsilon).divisors,
            S.nu d1 * lambda d1 * S.nu d2 * lambda d2 *
              (S.nu (d1.gcd d2))⁻¹ := by
      simpa [S, liuSelbergBoundingSieve] using
        (BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul (s := S) lambda)
    _ =
        ∑ d1 ∈ (liuPaperQModulus N epsilon).divisors,
          ∑ d2 ∈ (liuPaperQModulus N epsilon).divisors,
            lambda d1 * lambda d2 / Nat.totient (Nat.lcm d1 d2) := by
      apply Finset.sum_congr rfl
      intro d1 hd1
      apply Finset.sum_congr rfl
      intro d2 hd2
      have hd1dvd : d1 ∣ liuPaperQModulus N epsilon := (Nat.mem_divisors.mp hd1).1
      have hd2dvd : d2 ∣ liuPaperQModulus N epsilon := (Nat.mem_divisors.mp hd2).1
      have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1dvd hQpos
      have hd2pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2dvd hQpos
      have hgcd_dvd : d1.gcd d2 ∣ liuPaperQModulus N epsilon :=
        (Nat.gcd_dvd_left d1 d2).trans hd1dvd
      have hnu_gcd_ne : S.nu (d1.gcd d2) ≠ 0 := by
        exact (BoundingSieve.nu_pos_of_dvd_prodPrimes (s := S) hgcd_dvd).ne'
      have hnu_lcm :
          S.nu (d1.lcm d2) = S.nu d1 * S.nu d2 / S.nu (d1.gcd d2) :=
        S.nu_mult.map_lcm hnu_gcd_ne
      have hlcm_ne : d1.lcm d2 ≠ 0 :=
        Nat.lcm_ne_zero hd1pos.ne' hd2pos.ne'
      have hrecip :
          S.nu (d1.lcm d2) = 1 / Nat.totient (d1.lcm d2) := by
        simp [S, liuSelbergBoundingSieve, liuSelbergReciprocalTotient, hlcm_ne]
      calc
        S.nu d1 * lambda d1 * S.nu d2 * lambda d2 * (S.nu (d1.gcd d2))⁻¹ =
            lambda d1 * lambda d2 * (S.nu d1 * S.nu d2 / S.nu (d1.gcd d2)) := by
          ring
        _ = lambda d1 * lambda d2 * S.nu (d1.lcm d2) := by rw [← hnu_lcm]
        _ = lambda d1 * lambda d2 / Nat.totient (d1.lcm d2) := by
          simp [hrecip, div_eq_mul_inv, mul_assoc, mul_comm]
    _ = liuSelbergCoefficientFactor N epsilon lambda :=
      fullDivisors_quadraticSum_eq_liuSelbergCoefficientFactor_of_support hlambda










namespace LiuSelbergMainTermUpperBound


end LiuSelbergMainTermUpperBound

end MathlibNt.SieveTheory.LiuWeight
