module
public import TrialMargins

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)

theorem ceiling {f : ℕ → ℝ} (q : ∀ n, 0 ≤ f n ∧ d.T n ≤ f n) :
    score x φ c H f ≤ (H.card:ℝ) := by
  have p : 0 ≤ avg x φ c f := sum_nonneg fun n _ =>
    mul_nonneg (Localize.nonnegative _ _ _) (q n).1
  rcases p.eq_or_lt with a|a
  · rw [score,← a,div_zero]; positivity
  · rw [score,div_le_iff₀ a,mul_comm]
    exact (transfer d φ c q).2

variable (D : ∀ t, Data H t)
def oldLimit := liminf (fun t => score t φ c H (D t).W) atTop
def revisedLimit := liminf (fun t => score t φ c H (changed (D t))) atTop

/-- Use the same roots and probes for the two actual weighted means. -/
theorem limits
    (a : ∀ᶠ t in atTop, ∃ s : Losses, Moments (D t) φ c s ∧
      adjusted s ≤ Erase.charge φ c (D t)) :
    base0 ≤ oldLimit φ c D ∧ base1 ≤ revisedLimit φ c D := by
  have o := Eventually.of_forall (f:=atTop) (fun t => ceiling (D t) φ c (D t).positive)
  have r := Eventually.of_forall (f:=atTop) (fun t => ceiling (D t) φ c (covers (D t)))
  constructor
  · apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop o)
    filter_upwards [a] with t h
    obtain ⟨_,m,e⟩ := h
    exact (finite m e).1
  · apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop r)
    filter_upwards [a] with t h
    obtain ⟨_,m,e⟩ := h
    exact (finite m e).2

theorem all
    (a : ∀ᶠ t in atTop, ∃ s : Losses, Moments (D t) φ c s ∧
      adjusted s ≤ Erase.charge φ c (D t)) :
    26.01468994 < (oldLimit φ c D-1)*10^6 ∧
    26.05122716 < (revisedLimit φ c D-1)*10^6 ∧
    ∀ G : ℝ, 1 < G → G ≤ fullCharge →
      (G-oldLimit φ c D)/(G-1) < 0.99996808629 := by
  obtain ⟨v,w⟩ := limits φ c D a
  have p := margins.1.trans_le v
  refine ⟨by linarith only [p],by linarith only [w,margins.2],?_⟩
  intro G small upper
  have z : fullCharge - 1 < 0.815157 := insertion.2
  apply (div_lt_iff₀ (sub_pos.mpr small)).mpr
  linarith only [p,z,upper]
#print axioms all

end
end PrimeWindows.Gap.TrialBounds
