module
public import GapJointScore

@[expose] public section


/-! Compare exactly what must be added when widening the cutoff.
A saving needs a sharper upper estimate, not just a larger list. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

open Multi SieveKit ShiftTransfer ShiftTest Benchmark

theorem more_here (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) {b : ℕ} (even : b%2 = 0) (D : ℕ) (le : b ≤ D) :
    ∃ k, ∀ x ≥ k, (seen m x b).card + (D-b)/156 ≤ (seen m x D).card := by
  have aux (i : ℕ) : ∃ k, ∀ x ≥ k,
      (seen m x b).card+i ≤ (seen m x (b+156*i)).card := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨d,hd⟩ := see_next src no pos (by omega : (b+156*i)%2 = 0)
      refine ⟨max a d,fun x hx => ?_⟩
      have e := ha x (by omega)
      have j := hd x (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc b]
      omega
  obtain ⟨k,h⟩ := aux ((D-b)/156)
  exact ⟨k,fun x hx => (h x hx).trans (card_le_card (seen_mono _ _ (by omega)))⟩



#print axioms more_here


end
end PrimeWindows.Gap.Progression
