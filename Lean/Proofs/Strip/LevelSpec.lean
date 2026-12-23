module
public import Strip.SurvivorWeights
public import Strip.TripleSpec

@[expose] public section


/-! Common statement for the quantitative sweep, replayed under both
Lean pins. At each level the remainder uses that level's own weights. -/
namespace Strip.Frontier
open Real Filter Survivor
noncomputable section

def signed (X : ℕ) (B α : ℝ) :=
  let x : ℝ := (↑(4*X:ℕ):ℝ)
  let θ := log (x ^ (1/2:ℝ) / (log x)^B) / log X
  largeError X θ (fun _ => (X:ℝ)^α)

def Claim : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ α c : ℝ,
  6/11 < α → α ≤ 5/8 → c < 2/α * log (α/(3/11)-1) →
  ∀ᶠ X : ℕ in atTop,
    c * forecast X + signed X B α ≤ ((Survivor.rows X).card:ℝ) ∧
    ((Triple.target X).card:ℝ) ≤ 0.304805786602 * forecast X ∧
    ((Strip.rows X).card:ℝ) ≤ 0.08000266684 * forecast X

end
end Strip.Frontier
