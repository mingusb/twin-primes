import SurvivorMatch
import TripleMatch
import Strip.SurvivorClaim

/-! Lean 4.36 statement check for Strip.Survivor.Ordinary.comparison,
proved in Strip.SurvivorComparison under the 4.33 analytic pin.
Only the signed large-modulus sum is needed for the strict inequality.
The last step towards prime pairs also requires the far-share test. -/
namespace Calculator.ChenBridge.Survivors
open Finset Filter Classical ShiftTest PrimeWindows.Benchmark
open Strip.Survivor.Ordinary
noncomputable section

theorem statement : Strip.Survivor.Ordinary.Claim ↔
    ∀ θ : ℝ, 0 ≤ θ → θ < 1/2 → ∀ᶠ X : ℕ in atTop,
      0.000189586 * forecast X + residual X θ +
        Nested.count strict X 3 + 5 * nearCount X ≤ ((Nested.rows strict X).card:ℝ) := by
  unfold Strip.Survivor.Ordinary.Claim
  simp only [card_target,exact_rows]
  rfl

theorem margin (verified : Strip.Survivor.Ordinary.Claim) {θ : ℝ} (p : 0 ≤ θ) (q : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop,
      0.000189586 * forecast X + residual X θ + 5 * nearCount X ≤ (G X:ℝ) := by
  filter_upwards [statement.mp verified θ p q] with X h
  rw [←Nested.decompose,Nat.cast_add] at h
  have a : (Nested.pool strict X:ℝ) ≤ G X := Nat.cast_le.mpr (insideChen X)
  linarith only [a,h]

theorem strict_margin (verified : Strip.Survivor.Ordinary.Claim) {θ : ℝ}
    (p : 0 ≤ θ) (q : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop, -0.000189586 * forecast X < residual X θ →
      5 * nearCount X < G X ∧
      (5 * Nested.far Nested.base X ≤ 4 * Nested.pool Nested.base X → 0 < T X) := by
  filter_upwards [margin verified p q,eventually_ge_atTop (2^11)] with X h x
  intro r
  have g : (5:ℝ)*nearCount X < G X := by linarith only [h,r]
  refine ⟨by exact_mod_cast g,?_⟩
  intro f
  have a : (5:ℝ)*Nested.far Nested.base X ≤ 4*Nested.pool Nested.base X := by exact_mod_cast f
  have b := comparison x (f:=4/5) (by norm_num) (by linarith only [a])
  exact Nat.cast_pos.mp (by linarith only [g,b] : (0:ℝ) < T X)

#print axioms statement
#print axioms margin
#print axioms strict_margin
end
end Calculator.ChenBridge.Survivors
