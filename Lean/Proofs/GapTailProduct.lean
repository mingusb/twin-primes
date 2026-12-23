module
public import GapRate

@[expose] public section


/-! Uniform lower control of the normalization for 34 marks.
Telescoping over all integers is enough, since each omitted factor
would have been at most one. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

def falling (k n : ℕ) : ℝ := ∏ i ∈ range k, ((n:ℝ) - i)
def fraction (k n : ℕ) : ℝ := falling k n / (n:ℝ)^k
def localRatio (k n : ℕ) : ℝ := (1-k/(n:ℝ))/(1-1/(n:ℝ))^k

theorem range_bounds {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    0 < fraction k n ∧ fraction k n ≤ 1 := by
  have np : (0:ℝ) < n := by exact_mod_cast (hk.trans_le h)
  have pos (i) (m : i ∈ range k) : 0 < (n:ℝ)-i :=
    sub_pos.mpr (Nat.cast_lt.mpr ((mem_range.mp m).trans_le h))
  unfold fraction falling
  refine ⟨div_pos (prod_pos pos) (pow_pos np _),(div_le_one (pow_pos np _)).mpr ?_⟩
  have bound : (∏ i ∈ range k, ((n:ℝ)-i)) ≤ ∏ _i ∈ range k, (n:ℝ) :=
    prod_le_prod₀ (fun i hi => (pos i hi).le) fun _ _ => sub_le_self _ (by positivity)
  simpa using bound

theorem shift_product (k n : ℕ) :
    falling k (n+1) * ((n:ℝ)+1-k) = ((n:ℝ)+1) * falling k n := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    have step (a : ℕ) : falling (k+1) a = falling k a * ((a:ℝ)-k) :=
      prod_range_succ _ _
    rw [step,step,Nat.cast_add,Nat.cast_one,Nat.cast_succ,ih]
    ring

theorem telescopes {k n : ℕ} (hk : 0 < k) (le : k ≤ n) :
    localRatio k (n+1) * fraction k (n+1) = fraction k n := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast (hk.trans_le le)
  unfold localRatio fraction
  have h (u : ℝ) : 1-u/((n:ℝ)+1) = (n+1-u)/(n+1:ℝ) := by
    rw [sub_div,div_self (by positivity)]
  rw [Nat.cast_succ,h,h,add_sub_cancel_right,div_pow]
  field_simp
  linarith only [shift_product k n]

theorem local_bounds {k n : ℕ} (hk : 0 < k) (h : k < n) :
    0 < localRatio k n ∧ localRatio k n ≤ 1 := by
  have pos : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have l : (0:ℝ) < n := by linarith
  have t : (k:ℝ)/n < 1 := (div_lt_one l).mpr (by exact_mod_cast h)
  have a := (div_lt_one l).mpr pos
  have b := pow_pos (sub_pos.mpr a) k
  refine ⟨div_pos (sub_pos.mpr t) b,(div_le_one b).mpr ?_⟩
  have e := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/n:ℝ) by linarith) k
  simpa only [mul_neg,←mul_div_assoc,mul_one,←sub_eq_add_neg] using e

theorem telescoping_bound {k n : ℕ} (hk : 0 < k) (le : k ≤ n) :
    (∏ p ∈ Ioc k n, localRatio k p) * fraction k n = fraction k k := by
  induction n, le using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [←insert_Ioc_right_eq_Ioc_add_one h,prod_insert (by simp),mul_comm (localRatio _ _),
      mul_assoc,telescopes hk h,ih]

theorem uniform_product {k n : ℕ} (hk : 0 < k) (le : k ≤ n)
    {P : Finset ℕ} (sub : P ⊆ Ioc k n) :
    fraction k k ≤ ∏ p ∈ P, localRatio k p := by
  have pos (p : ℕ) (m : p ∈ Ioc k n) := (local_bounds hk (mem_Ioc.mp m).1).1.le
  rw [← telescoping_bound hk le]
  exact (mul_le_of_le_one_right (prod_nonneg pos) (range_bounds hk le).2).trans
    (prod_le_prod_of_subset_of_le_one₀ sub pos fun p hp _ =>
      (local_bounds hk (mem_Ioc.mp hp).1).2)

#print axioms uniform_product
end
end PrimeWindows.Gap.Bare
