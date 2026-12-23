module
public import RootTransfer

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)

open FiniteRows Renewal Buchstab Knots
def ordinary (m : ℝ) :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
    0.999999*u ≤ 17.740+12.865 ∧ 0.999999*v ≤ 0.859+0.123 ∧
    0.999999*w ≤ 0.2725+0.2071 ∧
    10^6*(m-tol) ≤ 953429.466+1530.669+u+v+w+FiniteRows.tails

theorem first {m : ℝ} (h : ordinary m) : m ≤ coarse+tol := by
  obtain ⟨u,v,w,p,q,r,g,i,j,t⟩ := h
  exact sub_le_iff_le_add.mp (Recompute.rounded p q r g i j t)

/-- The signed sum over prime hits is the residual analytic input.
Its comparison has to use the same two profiles as the ordinary estimate. -/
def primed (s : Losses) :=
  0.95551662473790042-(s.l+s.q)/10^6-
    truncated Recompute.inner Recompute.outer late - Bare.ε ≤ Erase.charge φ c d

def withColumns {m : Line → ℕ → ℝ} (h : Profiles m) : Losses :=
  makeLoss (inside_of_evidence (profiles h)) panel_in

def Rows (φ : Test) (c : ℕ → ℕ) (D : ∀ t, Data H t) :=
  (∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, Match (D t) φ c e) ∧
  (∀ᶠ t in atTop, ordinary (avg t φ c (D t).firstBlock)) ∧
  ∃ m : Line → ℕ → ℝ, ∃ h : Profiles m,
    (∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, Control (D t) (withColumns h) e) ∧
    ∀ᶠ t in atTop, primed (D t) φ c (withColumns h)

theorem three (D : ∀ t, Data H t) (a : Rows φ c D) :
    26.01468994 < (oldLimit φ c D-1)*10^6 ∧
    26.05122716 < (revisedLimit φ c D-1)*10^6 ∧
    ∀ G : ℝ, 1 < G → G ≤ fullCharge →
      (G-oldLimit φ c D)/(G-1) < 0.99996808629 := by
  apply all
  obtain ⟨h,v,m,p,z,g⟩ := a
  have x : 0 < tol/8 := by unfold tol; positivity
  filter_upwards [h _ x,v,z _ x,g] with t u w y j
  exact ⟨_,recover_moments u (first w) y,j⟩
#print axioms three

end
end PrimeWindows.Gap.TrialBounds
