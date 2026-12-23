module
public import LiftAmbiguity
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section


/-! Elementary population and rate certificates. All inequalities are
exact. No prime list or numerical evaluation of log log X is used. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem population {k X : ℕ} (a : 2^k ≤ X) :
    k * (primes X).card ≤ 2*X := by
  have v : (∏ p ∈ primes X, p) ∣ Nat.centralBinom X := by
    apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨b,c⟩ := mem_filter.mp hp
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    exact Nat.Prime.dvd_choose_add c (mem_Ioc.mp b).1 (mem_Ioc.mp b).1 (by
      have := (mem_Ioc.mp b).2; omega)
  have l : (2^k)^(primes X).card ≤ ∏ p ∈ primes X, p := by
    rw [←prod_const]
    exact prod_le_prod' (fun _ hp => a.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
  have u := (l.trans (Nat.le_of_dvd (Nat.centralBinom_pos _) v)).trans
    (Nat.centralBinom_le_four_pow _)
  rw [←pow_mul,show (4:ℕ)=2^2 by decide,←pow_mul] at u
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℕ) < 2)).mp u

theorem rates {X k l : ℕ} {a b : ℝ} (lo : 2^k ≤ X) (hi : X ≤ 2^l)
    (p : 0 < a) (_q : 0 < b)
    (s : exp a ≤ k * 0.6931471803) (t : l * 0.6931471808 ≤ exp b) :
    1/(2*b) ≤ ratioRate X ∧ ratioRate X ≤ 1/(2*a) := by
  have g : exp a ≤ log (X:ℝ) := by
    apply le_trans _ (Real.log_le_log (by positivity : (0:ℝ) < 2^k) (by exact_mod_cast lo))
    rw [Real.log_pow]
    exact s.trans (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity))
  have j : 0 < (X:ℝ) := by
    have : 0 < X := lt_of_lt_of_le (by positivity) lo
    positivity
  have h : log (X:ℝ) ≤ exp b := by
    apply le_trans (Real.log_le_log j (y:=(2:ℝ)^l) (by exact_mod_cast hi))
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity)).trans t
  have i := (exp_pos _).trans_le g
  have c : a ≤ Drift.scale X := (Real.le_log_iff_exp_le i).mpr g
  have d : Drift.scale X ≤ b := (Real.log_le_iff_le_exp i).mpr h
  have z := p.trans_le c
  exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
    one_div_le_one_div_of_le (by positivity) (by linarith)⟩

theorem trillion_rate : 1/8 ≤ ratioRate (10^12) ∧ ratioRate (10^12) ≤ 1/6 := by
  have s : exp 3 ≤ (39:ℕ) * (0.6931471803:ℝ) := by
    have u := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 3
    rw [←Real.exp_nat_mul] at u
    norm_num at u ⊢
    linarith only [u]
  have t : (40:ℕ) * (0.6931471808:ℝ) ≤ exp 4 := by
    have u := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    rw [←Real.exp_nat_mul] at u
    norm_num at u ⊢
    linarith only [u]
  have u := rates (by norm_num : (2:ℕ)^39 ≤ 10^12) (by norm_num : (10:ℕ)^12 ≤ 2^40)
    (by norm_num) (by norm_num) s t
  norm_num at u ⊢
  exact u



end
end GapTwo.Lift
