module
public import EraseSum

@[expose] public section


namespace PrimeWindows.Gap.Erase
open Progression Finset Form Localize Published Bare.Price Filter
noncomputable section
set_option maxHeartbeats 1600000

/-! Analytic obligations left by the pointwise and erasure calculations.
The numerator has a prime indicator and two erased profiles only. The
two denominator terms have neither an erasure nor a prime indicator. -/
namespace Data
variable {H : Finset ℕ} {x : ℕ} (d : Data H x)
def firstBlock (n : ℕ) := core (d.probe n) (d.y₁ n) (d.y₂ n)
def lastBlock (n : ℕ) :=
  Schur.border source (d.y₁ n) (d.y₂ n) (d.v₁ n) (d.v₂ n)
theorem split_mass (n : ℕ) : d.W n = d.firstBlock n + d.lastBlock n :=
  recover (d.first n) _ _ _ _
end Data

def Limits : Prop :=
  ∀ H : Finset ℕ, H.card = 34 → Admissible H → ∀ φ : Test,
    ∀ c : ℕ → ℕ, (∀ᶠ t in atTop, eligible H t (c t)) →
      ∃ d : (x : ℕ) → Data H x,
        (∀ l : ℝ, l < 0.9553671275858655 → ∀ᶠ x in atTop, l < charge φ c (d x)) ∧
        (∀ u : ℝ, 0.95500437253125 < u →
          ∀ᶠ x in atTop, total φ c (fun t => (d t).firstBlock) x < u) ∧
        (∀ v : ℝ, 0.000356444 < v →
          ∀ᶠ x in atTop, total φ c (fun t => (d t).lastBlock) x < v)

theorem comparisons (h : Limits) : Localize.Source := by
  intro H card adm φ c hc
  obtain ⟨d,q,p,r⟩ := h H card adm φ c hc
  refine ⟨fun t => (d t).W,fun t => (d t).T, Eventually.of_forall
    (fun t n _ => (d t).positive n), ?_, ?_⟩
  · intro l hl
    filter_upwards [q l hl] with x hx
    rwa [erase_average]
  · intro u hu
    let ε := (u - 0.95536081653125)/2
    filter_upwards [p (0.95500437253125+ε) (by unfold ε; linarith only [hu]),
      r (0.000356444+ε) (by unfold ε; linarith only [hu])] with x hx hy
    simp only [total,Data.split_mass,mul_add,sum_add_distrib] at hx hy ⊢
    unfold ε at hx hy
    linarith only [hx,hy]

theorem through_blocks (h : Limits) : printed := localize (comparisons h)
open Extract Smooth in
theorem six_rows (h : Limits) :
    5555 ≤ Tally After 0 1000000 ∧
    (∀ q : ℕ, 0 < q → ∃ j ∈ Icc 1 54, After (q*(6*j))) ∧
    (∃ d ≤ 1320, Regular 37 d ∧ After d) ∧
    (∃ d ≤ 1080, Regular 41 d ∧ After d) ∧
    (∃ d ≤ 456, Regular 43 d ∧ After d) ∧
    (∃ d ≤ 336, Regular 47 d ∧ After d) := by
  have p := through_blocks h
  exact ⟨(consequences p).2.1,(consequences p).2.2.1,(smooth_sizes p).2⟩

#print axioms comparisons
#print axioms six_rows
