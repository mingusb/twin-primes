import StartPool

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 230000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Bare.Price
variable (φ : Test) (d : Data H x)

def trial (w : ℕ → ℝ) (b : ∀ n, 0 ≤ w n ∧ d.T n ≤ w n) : Trial H where
  s := activeSet H φ x
  ρ := densityAt H φ x
  y := d.y₁
  v := d.v₁
  t := d.T
  w := w
  measure := fun _ _ => density_pos _ _ _ _
  ordinary := fun n _ => (b n).1
  minor := fun n _ => (b n).2
  square := fun _ _ => sub_le_self _ (sq_nonneg _)

def old := trial φ d d.W d.positive
def alt := trial φ d (TrialBounds.changed d) (TrialBounds.covers d)

theorem base_link : Linked (old φ d) source := by
  intro n _
  refine ⟨d.y₂ n,d.v₂ n,d.firstBlock n,rfl,?_,?_⟩
  · have k := (positive_table (d.first n) (d.y₁ n) (d.y₂ n) 0 0).2
    rw [recover (d.first n)] at k
    change (d.y₁ n)^2-(d.y₂ n)^2 ≤ core (d.probe n) (d.y₁ n) (d.y₂ n)
    simpa [signed,Schur.border] using k
  · change d.W n = d.firstBlock n + (lower source (d.y₁ n) (d.y₂ n) (d.v₁ n) (d.v₂ n) -
      ((d.y₁ n)^2-(d.y₂ n)^2))
    rw [d.split_mass,Data.lastBlock,Schur.border,lower]
    ring

theorem alt_link : Linked (alt φ d) Schur.fresh := by
  intro n _
  let r := d.firstBlock n + Schur.change.eval (d.y₁ n) (d.y₂ n)
  refine ⟨d.y₂ n,d.v₂ n,r,rfl,?_,?_⟩
  · have k := (pointwise_changed (d.first n) (d.y₁ n) (d.y₂ n) 0 0).1
    have p : 0 ≤ allowance (d.y₁ n) (d.y₂ n) := by unfold allowance;positivity
    have q := (max_le_iff.mp ((le_add_of_nonneg_right p).trans k)).2
    change (d.y₁ n)^2-(d.y₂ n)^2 ≤ core (d.probe n) (d.y₁ n) (d.y₂ n)+_
    simpa [signed,Schur.weight,Schur.border] using q
  · change Schur.weight _ _ _ _ _ = r + (lower Schur.fresh (d.y₁ n) (d.y₂ n) (d.v₁ n) (d.v₂ n) -
      ((d.y₁ n)^2-(d.y₂ n)^2))
    unfold Schur.weight r Schur.border lower
    ring

theorem fresh_price : lastTest Schur.fresh 58.535337766 := by
  norm_num [lastTest,pivots,Schur.fresh]

def reserve0 : ℝ := 0.000000424949163
def reserve1 : ℝ := 0.000000425179275

theorem proved_gains : 3.93*freeMass < reserve0 ∧ reserve0 < reserve1 ∧
    3.94*freeMass < reserve1 := by norm_num [freeMass,reserve0,reserve1]

theorem stronger0 (size : H.card=34) (input : 0.95537383807583 ≤ (old φ d).prime)
    (a : (old φ d).total ≤ 0.95534898496820) :
    reserve0 < (old φ d).pairMass := by
  have i := all_counts (base_link φ d) (by norm_num : (0:ℝ) ≤ 58.484896) full_source size
  unfold reserve0
  linarith only [i,input,a]

theorem stronger (size : H.card=34) (input : 0.95537383807583 ≤ (alt φ d).prime)
    (b : (alt φ d).total ≤ 0.95534895006331) :
    reserve1 < (alt φ d).pairMass := by
  have j := all_counts (alt_link φ d) (by norm_num : (0:ℝ) ≤ 58.535337766) fresh_price size
  unfold reserve1
  linarith only [j,input,b]
#print axioms stronger0
#print axioms stronger

end
end PrimeWindows.Gap.Frequency
