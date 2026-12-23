import LiftQuantize

/-! Two integer histograms of the same size differing by one twin. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def adjacent (n : ℕ) (a : ℕ → ℕ) (j : ℕ) :=
  (if j ≤ n then a j else 0) + if j = 0 then 0 else a (j-1)

def plusBins (n : ℕ) (a : ℕ → ℕ) (j : ℕ) := if Even j then adjacent n a j else 0
def minusBins (n : ℕ) (a : ℕ → ℕ) (j : ℕ) := if Even j then 0 else adjacent n a j

theorem adjacent_real (n : ℕ) (a : ℕ → ℕ) (j : ℕ) :
    (adjacent n a j:ℝ) = widen n 1 (fun i => (a i:ℝ)) j := by
  simp [adjacent,widen]

theorem split_constant (n : ℕ) {a : ℕ → ℕ} (h : a 0 = 1) :
    plusBins n a 0 = 1 ∧ minusBins n a 0 = 0 := by
  simp [plusBins,minusBins,adjacent,h]

theorem split_readings (n : ℕ) (a : ℕ → ℕ) (t : ℝ) :
    reading (range (n+2)) (plusBins n a) t - reading (range (n+2)) (minusBins n a) t =
    (1-t)*poly n (fun j => (a j:ℝ)) (-t) := by
  have d := multiply n 1 (fun i => (a i:ℝ)) (-t)
  rw [one_mul,←sub_eq_add_neg] at d
  rw [←d,reading,reading,←sum_sub_distrib,poly]
  apply sum_congr rfl
  intro j _
  rw [←adjacent_real,plusBins,minusBins]
  rcases Nat.even_or_odd j with h|h
  · simp [h,h.neg_pow]
  · simp [Nat.not_even_iff_odd.mpr h,h.neg_pow]

theorem split_counts (n : ℕ) (a : ℕ → ℕ) :
    (∑ j ∈ range (n+2), plusBins n a j) = ∑ j ∈ range (n+1), a j ∧
    (∑ j ∈ range (n+2), minusBins n a j) = ∑ j ∈ range (n+1), a j := by
  have d := split_readings n a 1
  have h : reading (range (n+2)) (plusBins n a) 1 + reading (range (n+2)) (minusBins n a) 1 =
      2*reading (range (n+1)) a 1 := by
    have b := multiply n 1 (fun i => (a i:ℝ)) 1
    rw [one_mul,one_add_one_eq_two] at b
    change _ = 2*poly n (fun i => (a i:ℝ)) 1
    rw [←b,reading,reading,←sum_add_distrib,poly]
    refine sum_congr rfl fun j _ => ?_
    rw [←adjacent_real,plusBins,minusBins]
    split <;> simp
  rw [sub_self,zero_mul] at d
  have u := sub_eq_zero.mp d
  have c : reading (range (n+2)) (minusBins n a) 1 = reading (range (n+1)) a 1 :=
    by linarith only [u,h]
  rw [reading_one,reading_one] at c u
  exact ⟨by exact_mod_cast u.trans c,by exact_mod_cast c⟩

#print axioms split_readings
#print axioms split_counts
end
end GapTwo.Lift
