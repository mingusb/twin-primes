import LiftGain

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def debt (m : ℕ) (r : ℝ) (X : ℕ) :=
  ∑ p ∈ primes X, if (p+2).Prime then (0:ℝ)
    else residual m (cardFactors (p+2)-1) * r^(cardFactors (p+2)-1)

theorem breakdown (d : ℕ) (r : ℝ) (X : ℕ) :
    value d r X = gain (2*d+1) * ((Soft.twins X).card:ℝ) - debt (2*d+1) r X := by
  simp only [value,expansion,←sum_neg_distrib,Soft.twins,←sum_boole,Finset.mul_sum,
    debt,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  split
  next h => rw [cardFactors_apply_prime h,Nat.sub_self,pow_zero,at_pair];ring
  next => ring

theorem index {p : ℕ} (e : ¬ (p+2).Prime) : 0 < cardFactors (p+2)-1 := by
  have u := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  have w : cardFactors (p+2) ≠ 1 := mt cardFactors_eq_one_iff_prime.mp e
  omega

theorem debt_nonnegative {r : ℝ} (u : 0 ≤ r) (m X : ℕ) : 0 ≤ debt m r X := by
  apply sum_nonneg
  intro p _
  split
  · exact le_rfl
  next e => exact mul_nonneg (unit m (index e)).1 (pow_nonneg u _)

theorem debt_mono {r : ℝ} (u : 0 ≤ r) (X : ℕ) :
    Antitone (fun m => debt m r X) := by
  refine antitone_nat_of_succ_le fun m => ?_
  apply sum_le_sum
  intro p _
  split
  · exact le_rfl
  next e => exact mul_le_mul_of_nonneg_right (decreasing m (index e)).2 (pow_nonneg u _)

theorem improves {r : ℝ} (u : 0 ≤ r) (X : ℕ) : Monotone (fun d => value d r X) := by
  intro a b h
  dsimp
  rw [breakdown,breakdown]
  have g : 2*a+1 ≤ 2*b+1 := by omega
  exact sub_le_sub (mul_le_mul_of_nonneg_right (gain_mono g) (Nat.cast_nonneg _))
    (debt_mono u X g)

theorem remainder {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1) (m X : ℕ) :
    debt m r X ≤ X * r^(m+1) := by
  have a : (primes X).card ≤ X := by
    unfold primes
    exact (card_le_card (filter_subset _ _)).trans (by simp [two_mul])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (pow_nonneg u (m+1)))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p _
  split
  · positivity
  next e =>
    rcases le_or_gt (cardFactors (p+2)-1) m with l|l
    · rw [zero_after (index e) l,zero_mul];positivity
    exact (mul_le_of_le_one_left (pow_nonneg u _) (unit m (index e)).2).trans
      (pow_le_pow_of_le_one u b l)

theorem exact_at {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1) {X d : ℕ}
    (h : (X:ℝ)*r^(2*d+2) < gain (2*d+1)) :
    0 < value d r X ↔ 0 < (Soft.twins X).card := by
  rw [breakdown,sub_pos]
  constructor
  · intro v
    by_contra! q
    rw [Nat.le_zero.mp q,Nat.cast_zero,mul_zero] at v
    exact v.not_ge (debt_nonnegative u _ _)
  intro g
  have p := gain_ge (2*d+1)
  exact ((remainder u b (2*d+1) X).trans_lt h).trans_le
    (le_mul_of_one_le_right (by linarith only [p]) (Nat.one_le_cast.mpr g))

theorem decision {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1) (X : ℕ) :
    0 < value (depth X) r X ↔ 0 < (Soft.twins X).card :=
  exact_at u b ((mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ u b)).trans_lt
    (dominates X))

#print axioms breakdown
#print axioms improves
#print axioms remainder
#print axioms decision
end
end GapTwo.Lift
