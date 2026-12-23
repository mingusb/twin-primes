module
public import OrderMass

@[expose] public section


/-! Elementary uniform bound for the weighted prime divisors of an
integer. We split at log x and use only primorial ≤ 4^n. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

theorem log_multipliers {m : ℕ} {u : ℝ} (hm : 0 < m) (h : log m ≤ exp u) :
    ∑ p ∈ m.primeFactors, log p ≤ exp u := by
  have z : 0 < ∏ p ∈ m.primeFactors, p :=
    prod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
  rw [← log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero),
    ← Nat.cast_prod]
  exact (log_le_log (by exact_mod_cast z)
    (Nat.cast_le.mpr (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)))).trans h

theorem exp_linear {a : ℝ} : exp a ≤ 1 + a * exp a := by
  have H := mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) (exp_pos a).le
  rw [← exp_add, neg_add_cancel,exp_zero] at H
  linarith

theorem coefficient {u q t : ℝ} (hu : 1 ≤ u) (hq : 0 < q)
    (small : q * exp (u*q/2) ≤ 1/1024) (ht : 1024 ≤ t) :
    exp (t*q) ≤ 1/512*t + 2/u*(t*exp (t*q)) := by
  rcases le_total t (u/2) with e|e
  · have b := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (show t*q ≤ u*q/2 by nlinarith)) hq.le).trans small
    have h : 0 ≤ t := by linarith
    have u' : 0 < u := by linarith
    have s : 0 ≤ 2/u*(t*exp (t*q)) := by positivity
    linarith only [s,ht,mul_le_mul_of_nonneg_left b h, exp_linear (a:=t*q)]
  · have h : 1 ≤ 2/u*t := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    linarith only [ht,mul_le_mul_of_nonneg_right h (exp_pos (t*q)).le]

theorem split_price {u q : ℝ} (hu : 1 ≤ u) (hq : 0 < q)
    (small : q * exp (u*q/2) ≤ 1/1024) (p : ℕ) (hp : p.Prime) (pl : 1024 ≤ log p) :
    (p:ℝ)^(q-1) ≤ 1/512*(log p*(p:ℝ)^(1/u-1)) + 2/u*(log p*(p:ℝ)^(q-1)) := by
  have p1 : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp.pos
  have pos : 0 < (p:ℝ) := by linarith
  have b := coefficient hu hq small pl
  rw [← rpow_def_of_pos pos] at b
  rw [rpow_sub_one pos.ne', rpow_sub_one pos.ne']
  have u' : 0 < u := by linarith
  have c := one_le_rpow p1 (by positivity : 0 ≤ 1/u)
  apply le_of_mul_le_mul_right _ pos
  rw [add_mul,mul_assoc (1/512:ℝ),mul_assoc (2/u),mul_assoc, mul_assoc,
    div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne']
  linarith only [b, mul_le_mul_of_nonneg_left c (log_nonneg p1)]

theorem light_prime_sum {u q : ℝ} (hu : 1 ≤ u) (hq : 0 < q) (hi : q ≤ 1)
    (small : q * exp (u*q/2) ≤ 1/1024)
    (price : exp (u*q) ≤ u*(u*q)/1024)
    (s : Finset ℕ) (sub : ∀ p ∈ s, p.Prime ∧ (p:ℝ) ≤ exp u ∧ 1024 ≤ log p) :
    ∑ p ∈ s, (p:ℝ)^(q-1) ≤ 24*u/1024 := by
  have u' : 0 < u := by linarith
  have ba (r : ℝ) (hr : 0 < r) (hi' : r ≤ 1) :
      r * ∑ p ∈ s, log p*(p:ℝ)^(r-1) ≤ 3*exp (u*r) := by
    have h : s ⊆ Nat.primesLE ⌊exp u⌋₊ := fun p hp =>
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (sub p hp).2.1,(sub p hp).1⟩
    refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h ?_) hr.le).trans
      ((prime_power hr hi' _).trans ?_)
    · intro i h _
      exact mul_nonneg (log_nonneg (Nat.one_le_cast.mpr
        (Nat.mem_primesLE.mp h).2.pos)) (by positivity)
    · have t := rpow_le_rpow (by positivity) (Nat.floor_le (exp_pos u).le) hr.le
      rw [rpow_def_of_pos (exp_pos u),log_exp] at t
      exact mul_le_mul_of_nonneg_left t (by norm_num)
  have lo := ba (1/u) (by positivity) ((div_le_one u').mpr hu)
  rw [mul_one_div_cancel u'.ne'] at lo
  have low : (∑ p ∈ s, log p*(p:ℝ)^(1/u-1)) ≤ 9*u := by
    rw [div_mul_eq_mul_div,one_mul] at lo
    exact (div_le_iff₀ u').mp (lo.trans (show 3*exp 1 ≤ 9 by linarith only [exp_one_lt_three]))
  have high : (∑ p ∈ s, log p*(p:ℝ)^(q-1)) ≤ 3*u^2/1024 := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [ba q hq hi,price]
  apply (sum_le_sum fun p hp => split_price hu hq small p (sub p hp).1 (sub p hp).2.2).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 1/512))
    (mul_le_mul_of_nonneg_left high (by positivity : 0 ≤ 2/u))).trans
  apply le_of_eq
  field_simp
  ring

end
end SingleBase.Pom
