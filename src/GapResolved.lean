import GapScoreClosure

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

def actual (s : Trial H) : ℝ := ∑ i ∈ s.s, s.ρ i * (s.w i * (hits H i).card)

theorem weighted {s : Trial H} : s.prime ≤ actual s := by
  apply sum_le_sum
  exact fun i hi => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (s.minor i hi) (Nat.cast_nonneg _)) (s.measure i hi)

theorem both_scores {a b : Trial H} (p : floorP-ε ≤ a.prime) (r : floorP-ε ≤ b.prime)
    (q : a.total ≤ capOld+ε) (s : b.total ≤ capNew+ε) :
    (1+oldRate)*a.total < actual a ∧ (1+newRate)*b.total < actual b := by
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left q (by norm_num [oldRate]))
    (scores.1.trans_le (p.trans weighted)),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left s (by norm_num [newRate]))
    (scores.2.1.trans_le (r.trans weighted))⟩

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

theorem required {s : Trial H} (ready : Ready s) : Price.Forces s newMass := by
  intro two
  have t := scores.2.2.2
  have u := bill ready.1 two
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ price by norm_num [price])
  linarith only [t,u,ready.2.1,ready.2.2]

theorem fixed {s : Trial H} (r : Price.Linked s Price.source)
    (p : floorP-ε ≤ s.prime) (q : s.total ≤ capOld+ε) : Price.Forces s oldMass := by
  intro two
  linarith only [Price.budget r Price.original two,p,q,scores.2.2.1]

theorem endpoint (fit : Fit H) (no : ¬RecursWithin 154) :
    ∃ b, ∀ s : Trial H, (∀ n ∈ s.s, b < n) → Ready s → newMass < paid s := by
  obtain ⟨b,h⟩ := separation no
  exact ⟨b,fun s l v => (required v (fun n p => two_or_less fit (l n p) h)).trans_le
    (restrict_mass s fit h l)⟩

theorem paired154 (source : LocalScores) (fit : Fit H)
    (use : ∀ k, ∃ x ≥ k, Pool.Necessary x →
      ∃ s : Trial H, Ready s ∧ Pool.Accept x s newMass) : RecursWithin 154 := by
  apply Pool.full154 source fit
  intro k
  obtain ⟨x,l,h⟩ := use k
  refine ⟨x,l,fun c => ?_⟩
  obtain ⟨s,b,a⟩ := h c
  exact .inr ⟨s,newMass,required b,a⟩

theorem cost_gap : 224*newMass < 0.00550296253 ∧
    0.00550296253 < 225*newMass := by norm_num [newMass]

#print axioms both_scores
#print axioms required
#print axioms fixed
#print axioms endpoint
#print axioms paired154
#print axioms cost_gap
end
end PrimeWindows.Gap.Schur
