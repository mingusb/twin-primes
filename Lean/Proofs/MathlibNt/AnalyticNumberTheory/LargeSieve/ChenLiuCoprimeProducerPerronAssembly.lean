module
public import MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerPerron
public import MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerHalfStepContour
public import MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerVerticalIntegral
public import MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIActualDyadicClosure

@[expose] public section


/-!
# The complete Pan source cell after Perron truncation

Both short and long polynomials are retained. The common half-step represents
the exact integer hyperbola, so there is no omitted boundary divisor term.
-/

noncomputable section
open Classical Complex Finset Filter MeasureTheory
open MathlibNt.SieveTheory.LiuWeight
open scoped BigOperators

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

theorem perron_polynomial_eq (S : Finset ℕ) (A : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) {q : ℕ} (χ : PrimitiveCharacter q) (s : ℂ) :
    liuPanPerronDirichletPolynomial S A χ.1 s = polynomial S A χ s := by
  unfold liuPanPerronDirichletPolynomial polynomial
  apply sum_congr rfl
  intro n hn
  have hn0 := (hS n hn).ne'
  rw [liuPanPerronZeroExtension_of_ne A hn0, liuPanPerronNatPower_of_ne hn0,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0)]
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [hlog, show -s * (Real.log n : ℂ) = -((Real.log n : ℂ) * s) by ring,
    Complex.exp_neg, div_eq_mul_inv]

theorem full_prime_polynomial_split {q : ℕ} (m H M : ℕ)
    (hHM : H ≤ M) (χ : PrimitiveCharacter q) (s : ℂ) :
    polynomial (Icc 1 M) (panSourceD m) χ s =
      panShortF₁ m H χ s + polynomial (Ioc H M) (panSourceD m) χ s := by
  have hset : Icc 1 M = Icc 1 H ∪ Ioc H M := by
    ext n
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 H) (Ioc H M) := by
    apply disjoint_left.mpr
    intro n hn hm
    have := mem_Icc.mp hn
    have := mem_Ioc.mp hm
    omega
  simp only [polynomial, hset, sum_union hd, panShortF₁]



theorem longF₂_differentiable {q : ℕ} (m H : ℕ) (T : ℝ)
    (χ : PrimitiveCharacter q) : Differentiable ℂ (longF₂ m H T χ) := by
  unfold longF₂ polynomial
  apply panFinitePolynomial_differentiable
  intro n hn
  exact (Nat.zero_le H).trans_lt (mem_Ioc.mp hn).1





/-- The reciprocal-totient primitive mass pays the number of conductors,
not the sum of their sizes. -/
theorem primitive_cell_constant_le {R E : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E) :
    (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
      ∑ _χ : PrimitiveCharacter q, E) ≤ 2 * R * E := by
  have hqpos (q : ℕ) (hq : q ∈ conductorCell R) : 0 < q := by
    have := (mem_Ioc.mp hq).1
    omega
  have hcard : ((conductorCell R).card : ℝ) ≤ 2 * R := by
    have hsub : conductorCell R ⊆ Icc 1 ⌊2 * R⌋₊ := by
      intro q hq
      exact mem_Icc.mpr ⟨hqpos q hq, (mem_Ioc.mp hq).2⟩
    have h := card_le_card hsub
    have hnat : (conductorCell R).card ≤ ⌊2 * R⌋₊ := by simpa using h
    exact (by exact_mod_cast hnat : ((conductorCell R).card : ℝ) ≤ ⌊2 * R⌋₊).trans
      (Nat.floor_le (by linarith))
  calc
    _ ≤ ∑ _q ∈ conductorCell R, E := by
      apply sum_le_sum
      intro q hq
      have hφ : (0 : ℝ) < q.totient := by
        exact_mod_cast Nat.totient_pos.mpr (hqpos q hq)
      have hχ : (Fintype.card (PrimitiveCharacter q) : ℝ) ≤ q.totient := by
        exact_mod_cast card_primitiveCharacter_le_totient q (hqpos q hq)
      simp only [sum_const, card_univ, nsmul_eq_mul]
      calc
        _ ≤ (q.totient : ℝ)⁻¹ * (q.totient * E) := by gcongr
        _ = E := by field_simp
    _ = ((conductorCell R).card : ℝ) * E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hE




theorem log_source_height_le {x : ℕ} (hx : 1 ≤ Real.log x) :
    Real.log (1 + panSourceHeight x) ≤ 3 * (Real.log x) ^ 2 := by
  have hT : 1 ≤ panSourceHeight x := by
    exact Real.one_le_exp_iff.mpr (by positivity)
  have htpos : 0 < panSourceHeight x := Real.exp_pos _
  have hlog := Real.log_le_log (by positivity : 0 < 1 + panSourceHeight x)
    (show 1 + panSourceHeight x ≤ 2 * panSourceHeight x by linarith)
  rw [Real.log_mul (by norm_num) htpos.ne', panSourceHeight, Real.log_exp] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  change Real.log (1 + Real.exp (2 * (Real.log (x : ℝ)) ^ 2)) ≤ _
  nlinarith

theorem halfStep_source_power_le_linear {x y : ℕ}
    (hx : 4 ≤ Real.log x) (hy : 1 ≤ y) (hyx : y ≤ x) :
    liuPanPerronHalfStep y ^ panSourceSigma x ≤ 2 * Real.exp 2 * y := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast source_pos_of_log (by linarith : 1 ≤ Real.log x)
  have hxlog : Real.log (x : ℝ) ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hyxR : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have hY : liuPanPerronHalfStep y ≤ (x : ℝ) ^ 2 := by
    unfold liuPanPerronHalfStep
    nlinarith
  have hlog := Real.log_le_log (halfStep_pos y) hY
  rw [Real.log_pow] at hlog
  have he : liuPanPerronHalfStep y ^ (1 / Real.log x) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos (halfStep_pos y)]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div, div_le_iff₀ (by linarith : 0 < Real.log (x : ℝ))]
    simpa using hlog
  rw [panSourceSigma, Real.rpow_add (halfStep_pos y), Real.rpow_one]
  calc
    _ ≤ liuPanPerronHalfStep y * Real.exp 2 :=
      mul_le_mul_of_nonneg_left he (halfStep_pos y).le
    _ ≤ (2 * (y : ℝ)) * Real.exp 2 := by
      gcongr
      unfold liuPanPerronHalfStep
      linarith
    _ = _ := by ring


end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer
