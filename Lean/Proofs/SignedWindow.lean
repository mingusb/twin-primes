module
public import SignedSweep
public import TwinSpecification

@[expose] public section


/-! One fixed level, the signed progression error at precisely that
level, and the far products from the same 3/11 cutoff. The two
remaining inequalities are neither inferred nor assumed as axioms. -/
namespace Calculator.ChenBridge.Sweep
open Filter Classical ShiftTest PrimeWindows.Benchmark Strip.Frontier
noncomputable section

def margin (c : ℝ) := c - 0.304805786602 - 5 * 0.08000266684

theorem from_band {X : ℕ} {B a c : ℝ} (x : 5 ≤ X) (h : band B a c X)
    (share : 5 * Nested.far strict X ≤ 4 * Nested.pool strict X) :
    margin c * forecast X + signed X B a ≤ 5 * (T X : ℝ) := by
  have s : 5 * (Nested.far strict X : ℝ) ≤ 4 * Nested.pool strict X := by
    exact_mod_cast share
  have f : (T X : ℝ) + nearCount X + Nested.far strict X = Nested.pool strict X := by
    exact_mod_cast Nested.split_pool x strict
  have r : (Nested.pool strict X : ℝ) + Nested.count strict X 3 =
      (Nested.rows strict X).card := by exact_mod_cast Nested.decompose strict X
  unfold margin
  linarith only [s,f,r,h.1,h.2.1,h.2.2]

theorem implication (analytic : Claim) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a c : ℝ, 6/11 < a → a ≤ 5/8 →
    c < 2/a * Real.log (a/(3/11)-1) →
    (∀ k : ℕ, ∃ X ≥ k, 5 * Nested.far strict X ≤ 4 * Nested.pool strict X ∧
      -(margin c * forecast X) < signed X B a) → PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨B,b,H⟩ := statement.mp analytic
  refine ⟨B,b,?_⟩
  intro a c p q h joint
  obtain ⟨m,r⟩ := eventually_atTop.mp (H a c p q h)
  apply TwinSpecification.unbounded.mpr
  intro k
  obtain ⟨X,x,l,e⟩ := joint (max 5 (max k m))
  have g := from_band (by omega : 5 ≤ X) (r X (by omega)) l
  have z : (0:ℝ) < T X := by linarith only [e,g]
  obtain ⟨u,w⟩ := Finset.card_pos.mp (Nat.cast_pos.mp z)
  obtain ⟨s,t⟩ := Finset.mem_filter.mp w
  exact ⟨u,lt_of_le_of_lt (by omega : k ≤ X) (inside.mp s).1,t⟩



end
end Calculator.ChenBridge.Sweep
