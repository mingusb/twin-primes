module
public import SingleFermat
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section


/-! Finite estimates for the distribution argument in C. Pomerance,
On the distribution of pseudoprimes (1981), Theorem 1. A primorial
inequality suffices here. We do not appeal to the prime number theorem. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

/-- A finite version of Abel summation. Pointwise control of partial sums
is preserved by nonnegative decreasing weights. -/
theorem weigh (f g w : ℕ → ℝ)
    (hf : ∀ n, ∑ k ∈ Icc 1 n, f k ≤ ∑ k ∈ Icc 1 n, g k)
    (hw : ∀ n ≥ 1, w (n+1) ≤ w n) (hp : ∀ n ≥ 1, 0 ≤ w n) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k * w k ≤ ∑ k ∈ Icc 1 n, g k * w k := by
  have h (m : ℕ) :
      ∑ k ∈ Icc 1 m, f k * w k + (∑ k ∈ Icc 1 m, g k) * w (m+1) ≤
        ∑ k ∈ Icc 1 m, g k * w k + (∑ k ∈ Icc 1 m, f k) * w (m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have b := mul_le_mul_of_nonneg_left (hw (m+1) (by omega))
        (sub_nonneg.mpr (hf (m+1)))
      rw [sum_Icc_succ_top (by omega) f,sum_Icc_succ_top (by omega) g] at b
      rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
        sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
      linarith only [ih,b]
  linarith only [h n,mul_le_mul_of_nonneg_right (hf n) (hp (n+1) (by omega))]

theorem powers {r : ℝ} (hr : 0 < r) (hi : r ≤ 1) (n : ℕ) :
    r * (∑ k ∈ Icc 1 n, (k:ℝ)^(r-1)) ≤ (n:ℝ)^r := by
  induction n with
  | zero => simp [zero_rpow hr.ne']
  | succ n ih =>
    let x : ℝ := (n:ℝ)+1
    have xp : 0 < x := by unfold x; positivity
    have hn : 1 + -(1/x) = (n:ℝ)/x := by
      field_simp
      unfold x
      ring
    have hs : -1 ≤ -(1/x) := by
      have h : 1 ≤ x := by unfold x; simp
      exact neg_le_neg ((div_le_one xp).mpr h)
    have a := rpow_one_add_le_one_add_mul_self hs hr.le hi
    rw [hn,div_rpow (by positivity) xp.le] at a
    have b := (div_le_iff₀ (rpow_pos_of_pos xp r)).mp a
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ, mul_add]
    apply (add_le_add_left ih _).trans
    change (n:ℝ)^r + r*x^(r-1) ≤ x^r
    rw [rpow_sub_one xp.ne']
    simp only [div_eq_mul_inv] at b ⊢
    linarith only [b]

theorem prime_log (n : ℕ) :
    (∑ k ∈ Icc 1 n, if k.Prime then log k else 0) ≤ (n:ℝ)*3 := by
  have eq : (Icc 1 n).filter Nat.Prime = n.primesLE := by
    ext k
    rw [mem_filter,mem_Icc,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  rw [← sum_filter,eq,← log_prod (fun k h =>
    Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp h).2.ne_zero),← Nat.cast_prod,
    ← primorial_eq_prod_primesLE]
  apply (log_le_log (by exact_mod_cast primorial_pos n)
    (show (primorial n:ℝ) ≤ (4:ℝ)^n by exact_mod_cast primorial_le_four_pow n)).trans
  rw [log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
    (by positivity)

theorem prime_power {r : ℝ} (hr : 0 < r) (hi : r ≤ 1) (n : ℕ) :
    r * ∑ p ∈ n.primesLE, log p * (p:ℝ)^(r-1) ≤ 3*(n:ℝ)^r := by
  let w (k : ℕ) := (k:ℝ)^(r-1)
  have s := weigh (fun k => if k.Prime then log k else 0) (fun _ => 3) w
    (fun k => by simpa using prime_log k)
    (fun k hk => rpow_le_rpow_of_nonpos (by exact_mod_cast hk : 0 < (k:ℝ))
      (by simp) (by linarith)) (fun _ _ => by unfold w; positivity) n
  have eq : (Icc 1 n).filter Nat.Prime = n.primesLE := by
    ext k
    rw [mem_filter,mem_Icc,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  simp only [ite_mul,zero_mul,← sum_filter,eq,← mul_sum] at s
  exact (mul_le_mul_of_nonneg_left s hr.le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (powers hr hi n) (by norm_num))

end
end SingleBase.Pom
