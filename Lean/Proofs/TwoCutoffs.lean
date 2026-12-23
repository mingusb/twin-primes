module
public import FactorTarget

@[expose] public section


/-! A comparison that avoids testing p+2 for primality. Both inputs are
counts made by stopping a divisor search below the square root. -/
namespace ShiftTest
open Classical ArithmeticFunction Finset Real
noncomputable section

def looseRows (X : ℕ) := (primes X).filter fun p => 2*X+2 < (p+2).minFac^5
def strictRows (X : ℕ) := (primes X).filter fun p => closeFactors (p+2)

theorem close_cube {n : ℕ} (h : 1 < n) (v : closeFactors n) : n < n.minFac^3 := by
  by_contra! c
  have a := Nat.pow_le_pow_left c 67
  rw [← pow_mul] at a
  exact (Nat.pow_lt_pow_right (Nat.minFac_prime (by omega : n ≠ 1)).one_lt
    (by decide : 200 < 3*67)).not_ge
      (a.trans ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 67 ≤ 99)).trans v))

theorem fourth {X p : ℕ} (e : X < p) (v : closeFactors (p+2)) : passes X p := by
  have z := close_cube (by omega : 1 < p+2) v
  have k := Nat.mul_le_mul_left ((p+2).minFac^3)
    (Nat.minFac_prime (by omega : p+2 ≠ 1)).two_le
  rw [passes,show 4 = 3+1 by rfl,pow_succ]
  omega

theorem strict_subset (X : ℕ) : strictRows X ⊆ looseRows X := by
  intro p v
  obtain ⟨a,b⟩ := mem_filter.mp v
  have e := (inside.mp (mem_filter.mp a).1).1
  have l : 2*X+2 < (p+2).minFac^4 := fourth e b
  exact mem_filter.mpr ⟨a,l.trans_le (Nat.pow_le_pow_right (Nat.minFac_pos _) (by decide))⟩

theorem strict_count (X : ℕ) : (strictRows X).card = T X + nearCount X := by
  have l : ((strictRows X).filter fun p => (p+2).Prime) = (band X).filter Twins := by
    ext p
    simp only [mem_filter,strictRows,primes,Twins]
    refine ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.2⟩,fun h => ⟨⟨⟨h.1,h.2.1⟩,?_⟩,h.2.2⟩⟩
    rw [closeFactors,h.2.2.minFac_eq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have r : ((strictRows X).filter fun p => ¬ (p+2).Prime) =
      (semiRows X).filter fun p => closeFactors (p+2) := by
    ext p
    simp only [mem_filter,strictRows,semiRows]
    constructor
    · rintro ⟨⟨a,c⟩,u⟩
      have e := (inside.mp (mem_filter.mp a).1).1
      have t := ShiftParity.countLimit (k:=3) (n:=p+2) (by omega)
        (close_cube (by omega) c)
      have j := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
      have k : cardFactors (p+2) ≠ 1 := fun z => u (cardFactors_eq_one_iff_prime.mp z)
      exact ⟨⟨a,atShift.mpr (fourth e c),by omega⟩,c⟩
    · rintro ⟨⟨a,_,t⟩,c⟩
      exact ⟨⟨a,c⟩,fun z => by rw [cardFactors_apply_prime z] at t; omega⟩
  have w := card_filter_add_card_filter_not (s:=strictRows X) (fun p => (p+2).Prime)
  rw [l,r] at w
  exact w.symm

theorem fifth_coefficient : (1.62:ℝ) < 4 * log (3/2) := by
  have h := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num : (1:ℝ)/5 < 1) 2
  rw [show ((1:ℝ)+1/5)/(1-1/5) = 3/2 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith

def FifthInput (M : ℕ → ℝ) : Prop :=
  ∃ b, ∀ X ≥ b, 0 < M X ∧ 1.62 * M X ≤ ((looseRows X).card:ℝ)

def oneInTwenty (X : ℕ) := (looseRows X).card ≤ 20 * (strictRows X).card

theorem one_window {X : ℕ} {m : ℝ} (lo : 1.62 * m ≤ ((looseRows X).card:ℝ))
    (up : (nearCount X:ℝ) ≤ 0.08001 * m) (share : oneInTwenty X) :
    0.00099 * m ≤ (T X:ℝ) := by
  unfold oneInTwenty at share
  rw [strict_count] at share
  have s : ((looseRows X).card:ℝ) ≤ 20 * ((T X:ℝ) + nearCount X) := by
    exact_mod_cast share
  linarith

theorem two_cutoffs {M : ℕ → ℝ} (f : FifthInput M) (c : CloseInput M)
    (gap : ∀ b : ℕ, ∃ X > b, oneInTwenty X) : PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨a,u⟩ := f
  obtain ⟨b,v⟩ := c (0.08001-balancedCoefficient) (by linarith only [coefficient])
  apply turn_iff.mpr
  intro j
  obtain ⟨X,e,w⟩ := gap (max j (max a b))
  have g := (le_max_right j (max a b)).trans e.le
  obtain ⟨m,lo⟩ := u X ((le_max_left a b).trans g)
  have y := v X ((le_max_right a b).trans g)
  have t : (0:ℝ) < T X :=
    lt_of_lt_of_le (by positivity) (one_window lo (by linarith only [y]) w)
  exact ⟨X,lt_of_le_of_lt (le_max_left j _) e,(exact_sign X).mpr (by exact_mod_cast t)⟩

#print axioms strict_subset
#print axioms strict_count
#print axioms fifth_coefficient
#print axioms one_window
#print axioms two_cutoffs
end
end ShiftTest
