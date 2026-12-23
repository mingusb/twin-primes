import Strip.SurvivorWeights
import Strip.TripleSpec

/-! Statement common to the analytic proof and calculator.
The remainder uses the actual centered prime counts in the band.
Its sign is retained. -/
namespace Strip.Survivor.Ordinary
open Filter Classical
noncomputable section

def residual (X : ℕ) (θ : ℝ) :=
  largeError X θ (fun _ => (X:ℝ) ^ (611/1000:ℝ))

def Claim : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1/2 → ∀ᶠ X : ℕ in atTop,
    0.000189586 * forecast X + residual X θ +
      (Triple.target X).card + 5 * (Strip.rows X).card ≤ ((Survivor.rows X).card:ℝ)

end
end Strip.Survivor.Ordinary
