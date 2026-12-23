module
public import RootAutomatic

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)
open FiniteRows Renewal Buchstab Knots
/-- Both scores with the comparison of products proved from the
squarefree support, uniqueness and bounded coefficients alone. -/
def Analytic (φ : Test) (c : ℕ → ℕ) (D : ∀ t, Data H t) :=
  RootBasis.Valid D ∧
  (∀ᶠ t in atTop, ordinary (avg t φ c (D t).firstBlock)) ∧
  ∃ m : Line → ℕ → ℝ, ∃ h : Profiles m,
    (∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, Control (D t) (withColumns h) e) ∧
    ∀ᶠ t in atTop, primed (D t) φ c (withColumns h)

theorem reduced_three (D : ∀ t, Data H t) (a : Analytic φ c D) :
    26.01468994 < (oldLimit φ c D-1)*10^6 ∧
    26.05122716 < (revisedLimit φ c D-1)*10^6 ∧
    ∀ G : ℝ, 1 < G → G ≤ fullCharge →
      (G-oldLimit φ c D)/(G-1) < 0.99996808629 := by
  exact three φ c D ⟨RootBasis.automatic φ c a.1,a.2⟩

#print axioms reduced_three

end
end PrimeWindows.Gap.TrialBounds
