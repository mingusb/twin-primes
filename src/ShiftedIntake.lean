import OneTestLimit
import ExactRange

/-! An interface for cumulative lower bounds on any population of prime
starts p. The direction supplied by a paper and the missing estimate
on the selected subpopulation are separate inputs. -/
namespace SingleBase
open Finset ShiftTransfer SieveFusion SieveKit
noncomputable section

abbrev Population := ℕ → Finset ℕ

def primeStarts (U : Population) : Prop :=
  ∀ X : ℕ, ∀ p ∈ U X, p.Prime ∧ p ≤ X

def large (U : Population) : Prop :=
  ∃ b c m : ℕ, ∀ X ≥ b, X ≤ (Nat.log 2 X)^m * (U X).card * c

/-- Only ask the screen about p+2. -/
def kept (U : Population) (X : ℕ) (s : Screen) :=
  (U X).filter fun p => s.keep (p+2) = true

def retention (U : Population) (s : ℕ → Screen) : Prop :=
  ∃ d a : ℕ, ∀ b : ℕ, ∃ X > b,
    (U X).card ≤ (Nat.log 2 X)^a * (kept U X (s X)).card * d

theorem if_finite {U : Population} (ok : primeStarts U) {K : ℕ}
    (no : ∀ p > K, p.Prime → ¬(p+2).Prime) (X : ℕ) (s : Screen) :
    (kept U X s).card ≤ K + (errs s (2*X+2)).card := by
  have sub : kept U X s ⊆ Icc 1 K ∪ (errs s (2*X+2)).image (·-2) := by
    intro p hp
    obtain ⟨w,yes⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := ok X p w
    rcases le_or_gt p K with l|l
    · exact mem_union_left _ (mem_Icc.mpr ⟨a.pos,l⟩)
    have := a.two_le
    exact mem_union_right _ (mem_image.mpr ⟨p+2,mem_filter.mpr
      ⟨mem_Ioc.mpr (by omega),yes,no p l a⟩,Nat.add_sub_cancel ..⟩)
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.add_le_add_left card_image_le _

theorem analyze {U : Population} (ok : primeStarts U) (size : large U)
    {s : ℕ → Screen} (required : ∀ X, usesTwo (s X)) (often : retention U s) :
    PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨f,c,m,h⟩ := size
  obtain ⟨d,a,r⟩ := often
  apply TwinSpecification.unbounded.mpr
  intro K
  by_contra! no
  obtain ⟨u,hu⟩ := uniform_errors (c*d) (m+a)
  obtain ⟨v,hv⟩ := poly_slack (2*c*d*K) (m+a)
  obtain ⟨X,hx,save⟩ := r (max f (max u v))
  obtain ⟨hf,b⟩ := max_le_iff.mp hx.le
  obtain ⟨l,g⟩ := max_le_iff.mp b
  have deficit := hu X l (s X) (required X)
  have low := hv X g
  have high := (h X hf).trans (Nat.mul_le_mul_right c (Nat.mul_le_mul_left _
    (save.trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ (if_finite ok no X (s X)))))))
  rw [pow_add] at low deficit
  linarith only [high,low,deficit]

theorem one_question {U : Population} (ok : primeStarts U) (size : large U)
    (often : retention U (fun _ => fermat 2)) :
    PaperLib.Nat.TwinPrimeConjecture :=
  analyze ok size (fun _ => just_two) often

theorem li_liu {u v : ℕ} (size : large (FactorRange.pool u v))
    (often : retention (FactorRange.pool u v) (fun _ => fermat 2)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply one_question _ size often
  intro X p hp
  classical
  obtain ⟨i,a,_⟩ := mem_filter.mp hp
  exact ⟨a,(mem_Icc.mp i).2⟩

#print axioms analyze
#print axioms li_liu
end
end SingleBase
