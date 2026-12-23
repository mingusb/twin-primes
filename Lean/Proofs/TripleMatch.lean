module
public import ChenMatch
public import Strip.TripleSpec

@[expose] public section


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


#print axioms triple_statement

end
end Calculator.ChenBridge
