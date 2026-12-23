import StartTapered
import StartUniform

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 175000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {i j : ℕ} {z u v δ : ℝ} {P : Finset ℕ}

open TrialBounds
variable {d : Data H x} {D : ∀ t, Data H t} {β : ℝ}

def allowed (H : Finset ℕ) (t : ℕ) := shifts t.primesLE (choices H)

theorem available (a : Admissible H) (t : ℕ) : (allowed H t).Nonempty := by
  rw [← Finset.card_pos]
  exact (prod_pos fun _ i => choices_nn a (Nat.mem_primesLE.mp i).2).trans_le
    (independent_choices (fun _ i => (Nat.mem_primesLE.mp i).2)
      (A:=choices H) (fun _ _ => filter_subset _ _))

open Recompute FiniteRows Renewal Buchstab Knots
def PerWheel (φ : Test) (D : ∀ t, Data H t) :=
  RootBasis.Valid D ∧
  ∃ m : Line → ℕ → ℝ, ∃ h : Profiles m,
    (∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, Control (D t) (withColumns h) e) ∧
    ∀ c : ℕ → ℕ, (∀ t, c t ∈ allowed H t) → ∀ᶠ x in atTop,
      ordinary (avg x φ c (D x).firstBlock) ∧ primed (D x) φ c (withColumns h)

theorem recover_common (adm : Admissible H) (w : PerWheel φ D) :
    Common φ D := by
  obtain ⟨r,m,h,a,k⟩ := w
  have j := uniform_index grows (available adm) (fun x i => ordinary (avg x φ (fun _ => i) (D x).firstBlock) ∧
      primed (D x) φ (fun _ => i) (withColumns h)) k
  exact ⟨r,j.mono (fun _ t i hi => (t i hi).1),m,h,a,j.mono (fun _ t i hi => (t i hi).2)⟩

theorem reduced (a : ∀ H : Finset ℕ, H.card=34 → Admissible H →
    ∃ (φ : Test) (D : ∀ t, Data H t), Narrow φ ∧ PerWheel φ D ∧ RegularV D) :
    Differences.Rows Follows ∧ Differences.Rows After := by
  apply shared_rows
  intro H c adm
  obtain ⟨φ,D,l,w,v⟩ := a H c adm
  exact ⟨φ,D,l,recover_common adm w,v⟩
#print axioms reduced

end
end PrimeWindows.Gap.Frequency
