module
public import SieveKit
public import FactSieveObstruction

@[expose] public section


/-! Mix upper bounds before summing over smaller prime factors. -/
namespace ColumnSieve
open Finset ShiftTest ShiftTest.Facts ShiftTest.Facts.Sieve
noncomputable section

abbrev Q (X y : ℕ) := candidates (2*X+2) y

structure Bound (X y : ℕ) where
  upper : ℕ → ℝ
  valid : ∀ q ∈ Q X y, ((column X q).card : ℝ) ≤ upper q

variable {X y : ℕ}

def total (a : Bound X y) := ∑ q ∈ Q X y, a.upper q

theorem safe (a : Bound X y) : ((composites X y).card : ℝ) ≤ total a := by
  have h : ((composites X y).card : ℝ) ≤
      ↑(∑ q ∈ Q X y, (column X q).card) := by exact_mod_cast cover X y
  rw [Nat.cast_sum] at h
  exact h.trans (sum_le_sum a.valid)

/-- R is the exact range of the imported theorem, including its side conditions. -/
def install (a : Bound X y) (R : ℕ → Prop) [DecidablePred R] (f : ℕ → ℝ)
    (proof : ∀ q ∈ Q X y, R q → ((column X q).card : ℝ) ≤ f q) : Bound X y where
  upper q := if R q then min (a.upper q) (f q) else a.upper q
  valid q h := by
    split
    · exact le_min (a.valid q h) (proof q h ‹_›)
    · exact a.valid q h

section
variable (a : Bound X y) (R : ℕ → Prop) [DecidablePred R] (f : ℕ → ℝ)
    (proof : ∀ q ∈ Q X y, R q → ((column X q).card : ℝ) ≤ f q)

theorem never_worse : total (install a R f proof) ≤ total a := by
  apply sum_le_sum
  intro q _
  by_cases r : R q <;> simp [install,r]

theorem strict (gain : ∃ q ∈ Q X y, R q ∧ f q < a.upper q) :
    total (install a R f proof) < total a := by
  apply sum_lt_sum
  · intro q _
    by_cases r : R q <;> simp [install,r]
  obtain ⟨q,h,r,lt⟩ := gain
  exact ⟨q,h,by simpa [install,r,min_eq_right lt.le] using lt⟩
end

def merge (a b : Bound X y) :=
  install a (fun _ => True) b.upper (fun q h _ => b.valid q h)

theorem dominates (a b : Bound X y) :
    total (merge a b) ≤ min (total a) (total b) := by
  apply le_min
  · exact never_worse _ _ _ _
  · apply sum_le_sum
    intro q _
    simp [merge,install]

/-- The old odd-window sieve, normalized to units of one column count. -/
def windowBound {U : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U) (lim : U^2 ≤ X)
    (hy : U ≤ y) : Bound X y where
  upper q := ((Sieve.length X q : ℝ) + error U) / harmonic (odds U)^2
  valid q h := by
    have i : 1 ∈ odds U :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hu⟩,Nat.prime_two.not_dvd_one⟩
    have one : 1 ≤ harmonic (odds U) := by
      simpa only [Nat.cast_one,div_one,harmonic] using single_le_sum
        (f:=fun x : ℕ => 1/(x:ℝ)) (fun _ _ => by positivity) i
    have t := window_simple hx hu lim (mem_filter.mp h).2.1
    rw [odds_eq (Or.inr (hy.trans_lt (mem_filter.mp h).2.2))] at t
    exact (le_div_iff₀ (pow_pos (zero_lt_one.trans_le one) 2)).mpr t

/-- A second, elementary estimate needs no sieve parameter. -/
def slots (hx : 3 ≤ X) (y : ℕ) : Bound X y where
  upper q := Sieve.length X q
  valid q h := by
    have k := (card_le_card (locate hx (mem_filter.mp h).2.1)).trans card_image_le
    rw [card_range] at k
    exact_mod_cast k

/-- A published pool lower bound and any valid column estimates can be combined. -/
def transfer (a : Bound X y) (hy : y ≤ X+2) (N n : ℕ) (hN : N ≤ poolSize X y)
    (gap : (n : ℝ) + total a ≤ N) : SieveKit.Floor X where
  value := n
  valid := by
    rw [pool_balance hy] at hN
    have e := (add_le_add_right (safe a) (n:ℝ)).trans gap
    have h : n + (composites X y).card ≤ N := by exact_mod_cast e
    omega

theorem forces (a : Bound X y) (hy : y ≤ X+2)
    (gap : total a < poolSize X y) : 0 < T X := by
  have h : (composites X y).card < poolSize X y :=
    by exact_mod_cast (safe a).trans_lt gap
  rw [pool_balance hy] at h
  omega

#print axioms strict
#print axioms dominates
#print axioms transfer
#print axioms forces
end
end ColumnSieve
