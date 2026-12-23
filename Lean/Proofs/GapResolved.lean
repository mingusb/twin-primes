module
public import GapScoreClosure

@[expose] public section


/-! Consequences for the prime count, for two-hit translates and for
the aggregate endpoint criterion. No inference from a small marginal
count to an upper bound on the weighted double hits is made. -/
namespace PrimeWindows.Gap.Schur
open Bare Finset Classical Progression
noncomputable section

variable {H : Finset ℕ}

def Uses (s : Trial H) :=
  ∀ i ∈ s.s, ∃ w y v : ℝ, Base w (s.y i) y ∧
    s.t i = Price.signed (s.y i) y (s.v i) v ∧ s.w i = weight w (s.y i) y (s.v i) v




theorem bill {s : Trial H} (r : Uses s)
    (two : ∀ i ∈ s.s, (hits H i).card ≤ 2) :
    s.prime - s.total ≤ price * s.pairMass := by
  unfold Trial.prime Trial.total Trial.pairMass energy Trial.pairs
  rw [← sum_sub_distrib,sum_filter,mul_sum]
  apply sum_le_sum
  intro i hi
  have nn := s.measure i hi
  have u := two i hi
  rw [←mul_sub]
  split
  next a =>
    rw [show (hits H i).card = 2 by omega,Nat.cast_ofNat,mul_comm (s.t i),mul_left_comm price]
    apply mul_le_mul_of_nonneg_left _ nn
    obtain ⟨w,y,v,b,ht,hw⟩ := r i hi
    rw [ht,hw]
    exact (compare b _ _).2.2
  next a =>
    rw [mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos nn
    rcases Nat.eq_zero_or_pos (hits H i).card with h|h
    · rw [h,Nat.cast_zero,mul_zero]
      exact sub_nonpos.mpr (s.ordinary _ hi)
    rw [show (hits H i).card = 1 by omega,Nat.cast_one,mul_one]
    exact sub_nonpos.mpr (s.minor _ hi)

def Ready (s : Trial H) := Uses s ∧ floorP-ε ≤ s.prime ∧ s.total ≤ capNew+ε






end
end PrimeWindows.Gap.Schur
