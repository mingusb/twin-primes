import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A lower bound along unbounded dyadic intervals from Mathlib's pole
estimate in an arithmetic progression. The elementary summation below
uses only positivity and the contribution from higher prime powers. -/
namespace PrimeBlocks
open Finset ArithmeticFunction vonMangoldt LSeries
noncomputable section
variable {q : ℕ} (a : ZMod q)

def block (j : ℕ) := (Ioc (2^j) (2^(j+1))).filter
  fun n : ℕ => n.Prime ∧ (n : ZMod q) = a

def primeWeight (x : ℝ) (n : ℕ) :=
  if n.Prime ∧ (n : ZMod q) = a then Real.log n / (n:ℝ)^x else 0

def other (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / n

theorem nonneg (x : ℝ) (n : ℕ) : 0 ≤ primeWeight a x n := by
  unfold primeWeight
  split
  · rename_i h
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le)) (by positivity)
  exact le_rfl

theorem smaller {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    primeWeight a x n ≤ primeWeight a 1 n := by
  unfold primeWeight
  split
  · rename_i h
    have hn : (1:ℝ) ≤ n := by exact_mod_cast h.1.one_le
    exact div_le_div_of_nonneg_left (Real.log_nonneg hn) (by simpa using zero_lt_one.trans_le hn)
      (Real.rpow_le_rpow_of_exponent_le hn hx)
  exact le_rfl

theorem split {x : ℝ} (hx : 1 < x) (n : ℕ) :
    residueClass a n / (n:ℝ)^x ≤ primeWeight a x n + other a n := by
  by_cases hp : n.Prime
  · by_cases h : (n : ZMod q) = a
    · simp [primeWeight,other,residueClass,hp,h,vonMangoldt_apply_prime]
    · simp [primeWeight,other,residueClass,hp,h]
  simp only [primeWeight,other,hp,false_and,ite_false,zero_add]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  apply div_le_div_of_nonneg_left (residueClass_nonneg a _) (by positivity)
  conv_lhs => rw [← Real.rpow_one n]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.le

/-- The count assumption pays for the whole block. The factor log 2
will cancel when the geometric series is summed. -/
theorem price {c x : ℝ} {j : ℕ} (hx : 1 < x)
    (cap : (j+1:ℝ)*(block a j).card ≤ c*2^j) :
    (∑ n ∈ Ioc (2^j) (2^(j+1)), primeWeight a x n) ≤
       c * Real.log 2 * ((2:ℝ)^(x-1))⁻¹^j := by
  let M := (((j:ℝ)+1)*Real.log 2)/((2:ℝ)^j)^x
  have h : (∑ n ∈ Ioc (2^j) (2^(j+1)), primeWeight a x n) =
      ∑ n ∈ block a j, Real.log n / (n:ℝ)^x := by
    simp only [block,primeWeight,sum_filter]
  have leaf : ∀ n ∈ block a j, Real.log n / (n:ℝ)^x ≤ M := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have h₁ : (2:ℝ)^j < n := by exact_mod_cast lo
    have h₂ : (n:ℝ) ≤ 2^(j+1) := by exact_mod_cast hi
    unfold M
    apply div_le_div₀ (by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity) _
      (by positivity) (Real.rpow_le_rpow (by positivity) h₁.le (by linarith))
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using
      Real.log_le_log ((by positivity : (0:ℝ)<2^j).trans h₁) h₂
  rw [h]
  apply (sum_le_card_nsmul _ _ _ leaf).trans
  rw [nsmul_eq_mul]
  have eq : ((2:ℝ)^j)^x = 2^j*((2:ℝ)^(x-1))^j := by
    rw [← mul_pow,Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0),
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Real.rpow_natCast_mul (by norm_num),
      mul_comm,Real.rpow_mul_natCast (by norm_num)]
  unfold M
  rw [eq,← mul_div_assoc,inv_pow,← div_eq_mul_inv]
  calc
    _ ≤ c*2^j*Real.log 2/(2^j*((2:ℝ)^(x-1))^j) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right cap (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    _ = _ := by
      rw [mul_comm c, mul_assoc, mul_div_mul_left _ _ (by positivity : (2:ℝ)^j ≠ 0)]

theorem telescoping {c x : ℝ} {j : ℕ} (hx : 1 < x) (hc : 0 ≤ c)
    (cap : ((j+1:ℕ)+1:ℝ)*(block a (j+1)).card ≤ c*2^(j+1)) :
    (x-1)*(∑ n ∈ Ioc (2^(j+1)) (2^(j+1+1)), primeWeight a x n)
       + c*((2:ℝ)^(x-1))⁻¹^(j+1) ≤ c*((2:ℝ)^(x-1))⁻¹^j := by
  have e : Real.log 2*(x-1)+1 ≤ (2:ℝ)^(x-1) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.add_one_le_exp _
  have v := mul_le_mul_of_nonneg_left (price a hx cap) (sub_nonneg.mpr hx.le)
  have y := mul_le_mul_of_nonneg_right e
    (by positivity : 0 ≤ c*((2:ℝ)^(x-1))⁻¹^(j+1))
  have eq : (2:ℝ)^(x-1)*(c*((2:ℝ)^(x-1))⁻¹^(j+1)) = c*((2:ℝ)^(x-1))⁻¹^j := by
    rw [pow_succ,mul_left_comm,mul_comm _ ((2^(x-1):ℝ)⁻¹),← mul_assoc ((2:ℝ)^(x-1)),
      mul_inv_cancel₀ (by positivity),one_mul]
  rw [eq] at y
  linarith only [v,y]

theorem accumulate {c x : ℝ} {b : ℕ} (hx : 1 < x) (hc : 0 ≤ c)
    (low : ∀ j > b, (j+1:ℝ)*(block a j).card ≤ c*2^j) (t : ℕ) :
    (x-1)*(∑ n ∈ Ioc 0 (2^(b+t+1)), primeWeight a x n) +
      c*((2:ℝ)^(x-1))⁻¹^(b+t) ≤
    (x-1)*(∑ n ∈ Ioc 0 (2^(b+1)), primeWeight a 1 n) + c := by
  induction t with
  | zero =>
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => smaller a hx.le n) (by linarith)
    · have g : (1:ℝ) ≤ 2^(x-1) :=
        Real.one_le_rpow (by norm_num) (by linarith)
      exact mul_le_of_le_one_right hc (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ g))
  | succ t ih =>
    change (x-1)*(∑ n ∈ Ioc 0 (2^(b+t+1+1)), primeWeight a x n) +
        c*((2:ℝ)^(x-1))⁻¹^(b+t+1) ≤ _
    rw [← sum_Ioc_consecutive _ (Nat.zero_le (2^(b+t+1))) (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.le_succ (b+t+1)))]
    linarith only [ih,telescoping a (j:=b+t) hx hc (low _ (by omega))]

end
end PrimeBlocks
