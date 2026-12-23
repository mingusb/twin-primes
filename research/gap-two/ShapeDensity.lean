import ShapeSaving

namespace GapTwo.Shape
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

variable {n v U : ℕ} {t w : ℝ}

theorem positive (U v i : ℕ) : 0 ≤ Clump.unit U v i :=
  sum_nonneg fun _ _ => by positivity

theorem mass_step {j : ℕ} {f : ℕ → ℝ}
    (r : ∀ b, (j.factorial:ℝ) * Clump.mass U v j b ≤ f b) (n : ℕ) :
    ((j+1).factorial:ℝ) * Clump.mass U v (j+1) n ≤ next (Clump.unit U v) f n := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_comm (j+1:ℝ),mul_assoc]
  apply (mul_le_mul_of_nonneg_left (Clump.recurse U v j n)
    (Nat.cast_nonneg (α:=ℝ) j.factorial)).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (r _) (positive U v i)

theorem order (U v n : ℕ) : 6*Clump.mass U v 3 n ≤ cube (Clump.unit U v) n := by
  have h (i : ℕ) : ((0:ℕ).factorial:ℝ) * Clump.mass U v 0 i ≤ base 0 0 i := by
    simpa [one] using Clump.constant U v i
  have g := mass_step (mass_step (mass_step h)) n
  norm_num [Nat.factorial] at g
  exact g

theorem prod_le (c : 0 ≤ t) (p : 0 ≤ w)
    (u : ∀ i < n, Clump.unit U v i ≤ w / slope t i) :
    cube (Clump.unit U v) n ≤ w^3 * total n t := by
  have e (i : ℕ) : 0 < slope t i := zero_lt_one.trans_le (le_add_of_nonneg_right (by positivity))
  rw [←tri]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost n c) (pow_nonneg p 3))
  rw [←vs_mul]
  refine vs_mono fun i j k g => ?_
  have r := mul_le_mul (mul_le_mul (u i (by omega)) (u j (by omega))
    (positive U v j) (div_nonneg p (e _).le)) (u k (by omega))
    (positive U v k) (mul_nonneg (div_nonneg p (e _).le) (div_nonneg p (e _).le))
  refine r.trans_eq ?_
  rw [div_mul_div_comm,div_mul_div_comm,triple,←mul_div_assoc,mul_one]
  ring

theorem weighted {n : ℕ} (t0 : 0 ≤ t) (p : 0 ≤ w)
    (u : ∀ i < n, Clump.unit U v i ≤ w / slope t i) :
    Clump.mass U v 3 n ≤ w^3 * total n t / 6 :=
  (le_div_iff₀' (by norm_num : (0:ℝ)<6)).mpr ((order U v n).trans (prod_le t0 p u))

#print axioms positive
#print axioms mass_step
#print axioms order
#print axioms prod_le
#print axioms weighted
end
end GapTwo.Shape
