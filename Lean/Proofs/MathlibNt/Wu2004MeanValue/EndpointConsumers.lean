module
public import MathlibNt.Wu2004MeanValue.MovingHighAggregate
public import MathlibNt.Wu2004MeanValue.RealEndpoints

@[expose] public section


/-!
# Real moving endpoints and the manuscript's prime-endpoint domain

The natural product profile `a * floor(r(a))` exactly retains every prime
at the real endpoint `r(a)`. On every nonempty manuscript block both prime
endpoints are at least the source prime, hence at least 2. No extension of
the logarithmic integral below 2 is used.
-/

namespace Wu2004MeanValue

open Classical Finset
open AnalyticNumberTheory.LargeSieve
open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer
open scoped BigOperators

noncomputable section

def realMovingAmplitude {q : ℕ} (A D : ℕ → ℂ) (r : ℕ → ℝ) (L U : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ a ∈ Ioc L U, A a * χ.1 (a : ZMod q) *
    ∑ p ∈ Icc 1 ⌊r a⌋₊, D p * χ.1 (p : ZMod q)

theorem realMovingAmplitude_eq_natural {q : ℕ} (A D : ℕ → ℂ) (r : ℕ → ℝ)
    (L U : ℕ) (χ : PrimitiveCharacter q) :
    realMovingAmplitude A D r L U χ =
      movingAmplitude A D (fun a => a * ⌊r a⌋₊) L U χ := by
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := (Nat.zero_le L).trans_lt (mem_Ioc.mp ha).1
  simp only [Nat.mul_div_cancel_left _ ha0]

theorem naturalProfile_le {x a : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (har : (a : ℝ) * r ≤ x) :
    a * ⌊r⌋₊ ≤ x := by
  have h := (mul_le_mul_of_nonneg_left (Nat.floor_le hr)
    (Nat.cast_nonneg a)).trans har
  exact_mod_cast h

def realMovingHighSource (f : ℕ → ℂ) (r : ℕ → ℝ) (h x L U : ℕ) (B : ℝ) : ℝ :=
  ∑ q ∈ Ioc ⌊lowConductor x B⌋₊ ⌊upperConductor x B⌋₊,
    (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
      ‖realMovingAmplitude (panSourceG f h) (panSourceD h) r L U χ‖

/-- Actual real prime cutoffs, common across the modulus sum, with no
rounding error and constants before the entire endpoint profile. -/
theorem chosen_high_source_real_moving_profile_log_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
      ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ (h L U : ℕ) (f : ℕ → ℂ) (r : ℕ → ℝ),
      (∀ a ∈ Ioc L U, 0 ≤ r a ∧ (a : ℝ) * r a ≤ x) →
      U ≤ x → (U : ℝ) ≤ (x : ℝ) ^ (1 - ε) →
      Real.log x ^ (2 * B) ≤ L → (∀ n, ‖f n‖ ≤ 1) →
      realMovingHighSource f r h x L U B ≤
        C * (x : ℝ) * Real.log x ^ (6 - B) +
          6984 * (Real.log x) ^ 2 / (x : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := chosen_high_source_common_moving_profile_log_saving
  refine ⟨C, hC, ?_⟩
  intro B ε hB hε
  obtain ⟨X₀, hX⟩ := hbound B ε hB hε
  refine ⟨X₀, ?_⟩
  intro x hx h L U f r hr hUx hUpow hL hf
  have hmain := hX x hx h L U f (fun a => a * ⌊r a⌋₊)
    (fun a ha => naturalProfile_le (hr a ha).1 (hr a ha).2) hUx hUpow hL hf
  simpa only [realMovingHighSource, realMovingAmplitude_eq_natural,
    movingHighSource] using hmain





end
end Wu2004MeanValue