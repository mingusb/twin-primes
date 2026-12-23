module
public import LiftSharp

@[expose] public section


namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
open GapTwo.Moments
noncomputable section

/-- Transfer the largest possible per-start loss to an arbitrary
generating-function value. The twin contribution is subtracted exactly. -/
theorem one_price {m j : ℕ} (p : 0 < j) {t : ℝ} (u : 0 ≤ t) (b : t ≤ 1/2) :
    2^tri m * (residual m j * t^j) ≤ gain m * t^(m+1) := by
  refine (mul_le_mul_of_nonneg_left (largest p u b) (by positivity : 0 ≤ (2:ℝ)^tri m)).trans_eq ?_
  rw [←mul_assoc,mul_comm _ (residual _ _),lead]

theorem total_price {t z : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) (u : 0 ≤ z) (m X : ℕ) :
    2^tri m * debt m (t*z) X ≤
      gain m * t^(m+1) * (Soft.mass z X - ((Soft.twins X).card:ℝ)) := by
  simp only [debt,Soft.mass,Tail.total,Soft.twins,←sum_boole,←sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro p _
  split
  next h => simp only [cardFactors_apply_prime h,Nat.sub_self,pow_zero,sub_self,mul_zero,le_refl]
  next h =>
    rw [sub_zero,mul_pow]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (one_price (m:=m) (index h) a b) (pow_nonneg u (cardFactors (p+2)-1))

def miss (m : ℕ) (r : ℝ) := r^(m+1)/(2:ℝ)^tri m

theorem charge {t z : ℝ} (a : 0 ≤ t) (b : t ≤ 1/2) (u : 0 ≤ z) (d X : ℕ) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (t*z) X ≤
      miss (2*d+1) t * (Soft.mass z X - ((Soft.twins X).card:ℝ)) := by
  have p := zero_lt_one.trans_le (gain_ge (2*d+1))
  rw [difference,miss]
  field_simp
  linarith only [total_price a b u (2*d+1) X]

theorem charge_starts {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1/2) (d X : ℕ) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) r X ≤
      miss (2*d+1) r * ((primes X).card - ((Soft.twins X).card:ℝ)) := by
  simpa [Soft.mass,Tail.total] using charge u b zero_le_one d X

theorem half (m : ℕ) : miss m (1/2) = 1/(2:ℝ)^tri (m+1) := by
  rw [miss,div_pow,one_pow,tri,pow_add 2 (tri m) (m+1),mul_comm ((2:ℝ)^tri m),div_div]

theorem x_limit {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1/2) (d X : ℕ) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) r X ≤
      ((X:ℝ) - (Soft.twins X).card) / 2^tri (2*d+2) := by
  have h : (primes X).card ≤ X :=
    (card_le_card (filter_subset _ _)).trans (show (Ioc X (2*X)).card ≤ X by simp [two_mul])
  have v : (Soft.twins X).card ≤ (primes X).card := card_le_card (filter_subset _ _)
  have w : miss (2*d+1) r ≤ miss (2*d+1) (1/2) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ u b _) (by positivity)
  refine (charge_starts u b d X).trans ((mul_le_mul w
    (sub_le_sub (Nat.cast_le.mpr h) (le_refl ((Soft.twins X).card:ℝ))) (sub_nonneg.mpr (Nat.cast_le.mpr v))
    (by unfold miss;positivity)).trans_eq ?_)
  rw [half,one_div,inv_mul_eq_div]

#print axioms charge
#print axioms charge_starts
#print axioms x_limit
end
end GapTwo.Lift
