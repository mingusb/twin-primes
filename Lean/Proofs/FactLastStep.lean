module
public import FactTwoBases

@[expose] public section


/-! Pin down the missing estimate for the two-base test. The sharpness
claim is about a system of numerical inequalities, never a model for primes. -/
namespace ShiftTest.Facts
open Finset Classical Filter
noncomputable section

def pool23 (X : ℕ) := (primes X).filter fun p => atMostTwo (p+2)
def rejected23 (X : ℕ) :=
  ((pool23 X).filter fun p => ¬ twoBases (p+2)).card
def accepted23 (X : ℕ) := (passes23 X atMostTwo).card

theorem ledger23 (X : ℕ) : rejected23 X + accepted23 X = (pool23 X).card := by
  have e : (pool23 X).filter (fun p => twoBases (p+2)) = passes23 X atMostTwo := by
    ext p
    simp [pool23,passes23,and_assoc]
  rw [rejected23,accepted23,← e,add_comm]
  exact card_filter_add_card_filter_not (s:=pool23 X) (fun p => twoBases (p+2))

theorem actual_bound (X : ℕ) :
    (pool23 X).card ≤ rejected23 X + (exceptions23 X).card + T X := by
  have h : accepted23 X ≤ T X + (exceptions23 X).card :=
    count23 X (eligible:=atMostTwo) (fun _ _ => id)
  have := ledger23 X
  omega

theorem from_rejections
    (h : ∀ a : ℕ, ∃ X > a, rejected23 X + (exceptions23 X).card < (pool23 X).card) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply turn_iff.mpr
  intro a
  obtain ⟨X,gt,room⟩ := h a
  have := actual_bound X
  exact ⟨X,gt,(exact_sign X).mpr (by omega)⟩

/-- Even if one knows the exact pool count C, an upper bound R on
rejections and an upper bound E on passing composites suffice on their
own precisely when their sum is below C. -/
theorem sharp_counts (C R E : ℕ) :
    (∀ t bad fail : ℕ, t + bad + fail = C → bad ≤ E → fail ≤ R → 0 < t)
    ↔ R + E < C := by
  constructor
  · intro h
    by_contra! le
    have := h 0 (min E C) (C-min E C) (by omega) (min_le_left ..) (by omega)
    omega
  · intros
    omega

theorem zero_feasible (C E : ℕ) :
    ∃ t bad fail : ℕ, t + bad + fail = C ∧ bad ≤ E ∧ fail ≤ C ∧ t = 0 :=
  ⟨0,0,C,by omega⟩

#print axioms ledger23
#print axioms actual_bound
#print axioms from_rejections
#print axioms sharp_counts
#print axioms zero_feasible
end
end ShiftTest.Facts
