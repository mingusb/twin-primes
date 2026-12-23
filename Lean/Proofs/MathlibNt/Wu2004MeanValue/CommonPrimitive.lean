module
public import MathlibNt.Wu2004MeanValue.LowRealEndpoints
public import MathlibNt.Wu2004MeanValue.EndpointConsumers

@[expose] public section


/-!
# Whole primitive source for a common real prime profile

The conductor split exponent is independent of any later modulus exponent.
Both source and prime variables retain their cofactor coprimality screens.
-/

namespace Wu2004MeanValue

open Classical Finset Filter
open AnalyticNumberTheory.LargeSieve
open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer
open scoped BigOperators Topology

noncomputable section

def commonPrimitiveSource (f : ℕ → ℂ) (r : ℕ → ℝ) (h Q L U : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
    ‖realMovingAmplitude (panSourceG f h) (panSourceD h) r L U χ‖


theorem panSourceD_sum_eq_lowPrimeSet {q : ℕ} (χ : PrimitiveCharacter q)
    (h : ℕ) (r : ℝ) :
    (∑ p ∈ Icc 1 ⌊r⌋₊, panSourceD h p * χ.1 (p : ZMod q)) =
      ∑ p ∈ lowPrimeSet r h, χ.1 (p : ZMod q) := by
  have hs : (Icc 1 ⌊r⌋₊).filter (fun p => p.Coprime h ∧ p.Prime) =
      lowPrimeSet r h := by
    ext p
    simp only [lowPrimeSet, mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, hp⟩, hc, hprime⟩
      exact ⟨by omega, hprime, hc⟩
    · rintro ⟨hp, hprime, hc⟩
      exact ⟨⟨hprime.one_le, by omega⟩, hc, hprime⟩
  rw [← hs, sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [panSourceD, ite_mul, one_mul, zero_mul]

theorem commonPrimitiveSource_eq_lowRealMovingSource (f : ℕ → ℂ) (r : ℕ → ℝ)
    (h Q L U : ℕ) :
    commonPrimitiveSource f r h Q L U =
      lowRealMovingSource (panSourceG f h) (fun _ _ => r) (Ioc L U) h Q := by
  simp only [commonPrimitiveSource, lowRealMovingSource, realMovingAmplitude,
    panSourceD_sum_eq_lowPrimeSet]

theorem commonPrimitiveSource_mono (f : ℕ → ℂ) (r : ℕ → ℝ)
    (h L U : ℕ) {Q R : ℕ} (hQR : Q ≤ R) :
    commonPrimitiveSource f r h Q L U ≤ commonPrimitiveSource f r h R L U := by
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hQR)
  intro q _ _
  positivity

theorem commonPrimitiveSource_split (f : ℕ → ℂ) (r : ℕ → ℝ)
    (h Q L U T : ℕ) (hT : 1 ≤ T) :
    commonPrimitiveSource f r h Q L U =
      commonPrimitiveSource f r h (min Q T) L U +
        ∑ q ∈ Ioc T Q, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
          ‖realMovingAmplitude (panSourceG f h) (panSourceD h) r L U χ‖ := by
  have hs : Icc 2 Q = Icc 2 (min Q T) ∪ Ioc T Q := by
    ext q
    simp only [mem_union, mem_Icc, mem_Ioc, le_min_iff]
    omega
  have hd : Disjoint (Icc 2 (min Q T)) (Ioc T Q) := by
    apply disjoint_left.mpr
    intro q hq hq'
    have := mem_Icc.mp hq
    have := mem_Ioc.mp hq'
    omega
  unfold commonPrimitiveSource
  rw [hs, sum_union hd]

theorem commonPrimitiveSource_le_low_add_high (f : ℕ → ℂ) (r : ℕ → ℝ)
    (h x Q L U : ℕ) (b : ℝ)
    (hlog : 1 ≤ Real.log (x : ℝ)) (hb : 0 ≤ b)
    (hQ : (Q : ℝ) ≤ Real.sqrt x / Real.log (x : ℝ) ^ b) :
    commonPrimitiveSource f r h Q L U ≤
      lowRealMovingSource (panSourceG f h) (fun _ _ => r)
        (Ioc L U) h ⌊Real.log (x : ℝ) ^ b⌋₊ +
      realMovingHighSource f r h x L U b := by
  have hT : 1 ≤ ⌊Real.log (x : ℝ) ^ b⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using
      (Real.one_le_rpow hlog hb))
  rw [commonPrimitiveSource_split f r h Q L U _ hT]
  apply add_le_add
  · rw [← commonPrimitiveSource_eq_lowRealMovingSource]
    exact commonPrimitiveSource_mono f r h L U (min_le_right _ _)
  · apply sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (Nat.le_floor hQ))
    intro q _ _
    positivity




end
end Wu2004MeanValue