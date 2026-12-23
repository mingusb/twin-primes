module
public import GapTaggedPair
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section


/-! For prime pairs use just the 34-position theorem. For consecutive
primes keep the stronger residue-class input separate. -/
namespace PrimeWindows.Gap.Progression.Smooth
open Finset Classical
noncomputable section

def Regular (r d : ℕ) := 0 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ r

def Pair (d : ℕ) : Prop := ∀ B, ∃ p > B, p.Prime ∧ (p+d).Prime

structure Shape (r D : ℕ) (H : Finset ℕ) : Prop where
  size : H.card = 34
  misses : Admissible H
  range : ∀ a ∈ H, a ≤ D
  edges : ∀ a ∈ H, ∀ b ∈ H, a < b → b-a ∣ (Nat.factorial r)^2

def Fits (r D : ℕ) : Prop := ∃ H, Shape r D H

theorem condition {r D a b : ℕ} {H : Finset ℕ} (s : Shape r D H)
    (ha : a ∈ H) (hb : b ∈ H) (lt : a < b) :
    b-a ≤ D ∧ Regular r (b-a) := by
  refine ⟨(Nat.sub_le _ _).trans (s.range b hb),by omega,fun p hp dv => ?_⟩
  exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (dv.trans (s.edges a ha b hb lt)))

theorem cutoff (s : Finset ℕ) :
    ∃ B, ∀ p d, B < p → d ∈ s → p.Prime → (p+d).Prime → Pair d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨m,u⟩ := ih
    by_cases e : Pair a
    · refine ⟨m,fun p d l hd pr qr => ?_⟩
      rcases mem_insert.mp hd with rfl|h
      · exact e
      exact u _ _ l h pr qr
    unfold Pair at e
    push Not at e
    obtain ⟨b,hb⟩ := e
    refine ⟨m+b,fun p d l hd pr qr => ?_⟩
    rcases mem_insert.mp hd with rfl|h
    · exact (hb p (by omega) pr qr).elim
    exact u _ _ (by omega) h pr qr





end
end PrimeWindows.Gap.Progression.Smooth
