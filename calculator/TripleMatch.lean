import ChenMatch
import Strip.TripleSpec

/-! Constants for the count of ordered three-prime partners. This file
checks the same source statement against the main calculator in Lean 4.36.
The unconditional proof of the larger cap runs under the 4.33 pin. -/
namespace Calculator.ChenBridge
open ShiftTest Filter PrimeWindows.Benchmark Classical
noncomputable section

theorem card_target (X : ℕ) :
    (Strip.Triple.target X).card = Nested.count strict X 3 := by
  unfold Nested.count
  congr 1
  ext p
  unfold Strip.Triple.target Nested.rows
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
  rfl

theorem triple_statement (c : ℝ) :
    Strip.Triple.Bound c ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (Nested.count strict X 3:ℝ) ≤ (c+ε)*forecast X := by
  unfold Strip.Triple.Bound
  simp only [card_target]
  rfl

def lowerTarget : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (survivorPrice-ε)*forecast X ≤ (Nested.rows strict X).card

theorem exact_inputs :
    Inputs ↔ lowerTarget ∧ Strip.Triple.Bound triplePrice ∧ Strip.Claim := by
  exact ⟨fun a => ⟨a.survivors,(triple_statement _).mpr a.triples,a.close⟩,
    fun ⟨s,t,n⟩ => ⟨s,(triple_statement _).mp t,n⟩⟩

theorem fallback {X : ℕ} (big : 2^11 ≤ X)
    (d : ((Strip.Triple.target X).card:ℝ) ≤ 0.304805786602*Strip.forecast X)
    (n : ((Strip.rows X).card:ℝ) ≤ 0.08000267*Strip.forecast X)
    (s : 0.65318*forecast X ≤ (Nested.rows strict X).card) :
    0.348374213398 * forecast X ≤ G X ∧
    ((Nested.far Nested.base X:ℝ) ≤ 0.77035 * Nested.pool Nested.base X →
     0.0000014681068507 * forecast X ≤ T X) := by
  rw [card_target] at d
  change (Nested.count strict X 3:ℝ) ≤ 0.304805786602*forecast X at d
  change (nearCount X:ℝ) ≤ 0.08000267*forecast X at n
  have w := Nested.supply (c:=strict) s d
  have i : (Nested.pool strict X:ℝ) ≤ G X := Nat.cast_le.mpr (insideChen X)
  have k : 0.348374213398 * forecast X ≤ G X := by linarith only [w,i]
  refine ⟨k,?_⟩
  intro f
  linarith only [comparison big (f:=0.77035) (by norm_num) f,k,n]

#print axioms triple_statement
#print axioms exact_inputs
#print axioms fallback
end
end Calculator.ChenBridge
