import Strip.Spec
import ChenCosts

/-! Check the target of the separately pinned distribution project
against the exact calculator definition. No distribution lemma here. -/
namespace Calculator.ChenBridge
open Filter PrimeWindows.Benchmark ShiftTest

theorem close_statement :
    Strip.Claim ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (ShiftTest.nearCount X:ℝ) ≤ (4*Real.log (101/99)+ε)*forecast X := by
  rfl

theorem close_explicit (c : Strip.Claim) : ∀ᶠ X : ℕ in atTop,
    (ShiftTest.nearCount X:ℝ) ≤ 0.08000267 * forecast X := by
  have log : Real.log (101/99) < 0.02000066671 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.02000066671) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have e := close_statement.mp c (0.08000267 - 4 * Real.log (101/99)) (by linarith)
  rwa [add_sub_cancel] at e

theorem strengthened (a : Inputs) : ∀ᶠ X : ℕ in atTop,
    0.00053365*forecast X + 5*ShiftTest.nearCount X ≤ (G X:ℝ) ∧
    ((Nested.far Nested.base X:ℝ) ≤ 0.8002*Nested.pool Nested.base X →
     0.0000266206*forecast X ≤ (T X:ℝ)) ∧
    ((Nested.far Nested.base X:ℝ) ≤ 0.80026*Nested.pool Nested.base X →
     0.00000258778*forecast X ≤ (T X:ℝ)) := by
  filter_upwards [floors a,close_explicit (close_statement.mpr a.close),
    eventually_ge_atTop (2^11)] with X h n big
  refine ⟨by linarith only [h.1,n],?_,?_⟩
  · intro f
    linarith only [comparison big (f:=0.8002) (by norm_num) f,h.1,n]
  · intro f
    linarith only [comparison big (f:=0.80026) (by norm_num) f,h.1,n]

#print axioms close_statement
#print axioms strengthened
end Calculator.ChenBridge
