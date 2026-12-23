module
public import OrderSum

@[expose] public section


/-! Instead of a pointwise upper bound for the divisor function,
combine two counts for every shared divisor t of A and n. Their
minimum is at most their geometric mean. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

theorem overlap {A N H : ℕ} (hp : 0 < H) :
    ((smallPart A N H).card:ℝ) ≤
      ((N:ℝ)/√(H:ℝ)) * ∑ d ∈ A.divisors, (d:ℝ)^((1:ℝ)/2-1) := by
  unfold smallPart
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have dp := Nat.pos_of_mem_divisors hd
  have p : 0 < (d:ℝ) := by exact_mod_cast dp
  have q : 0 < (H:ℝ) := by exact_mod_cast hp
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  let x : ℝ := ↑(min (N/d) (N/H))
  have b : x * (d:ℝ) ≤ N := (le_div_iff₀ p).mp
    ((Nat.cast_le.mpr (min_le_left _ _)).trans Nat.cast_div_le)
  have c : x * (H:ℝ) ≤ N := (le_div_iff₀ q).mp
    ((Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le)
  have xp : 0 ≤ x := Nat.cast_nonneg _
  have t := mul_le_mul b c (by positivity) (by positivity)
  have y : x * √(H:ℝ) * √(d:ℝ) ≤ N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow,sq_sqrt p.le,sq_sqrt q.le]
    linarith only [t]
  rw [show (1:ℝ)/2-1 = -(1/2) by norm_num,rpow_neg p.le,← sqrt_eq_rpow,←div_eq_mul_inv]
  apply (le_div_iff₀ (sqrt_pos.mpr p)).mpr
  apply (le_div_iff₀ (sqrt_pos.mpr q)).mpr
  rwa [mul_right_comm]

theorem half_weight {A j : ℕ} {u : ℝ} (sz : A ≤ 2^j) (nz : A ≠ 0) (pj : 0 < j)
    (size : (j:ℝ) ≤ (exp u/(256*u))^2) (big : 4096 ≤ u) :
    ∑ d ∈ A.divisors, (d:ℝ)^((1:ℝ)/2-1) ≤ exp (exp u/(16*u)) := by
  have pm := sparse (by norm_num : (0:ℝ) < 1/2) (by norm_num) pj A.primeFactors
    (fun p h => (Nat.mem_primeFactors.mp h).1.pos) (factors_bound nz sz)
  apply (divisor_mass (by norm_num : (1:ℝ)/2 ≤ 1/2)).trans
  apply exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left pm (by norm_num : (0:ℝ) ≤ 4)).trans
  have up : 0 < u := by linarith
  rw [←sqrt_eq_rpow]
  have w := sqrt_le_iff.mpr ⟨by positivity,size⟩
  field_simp at w ⊢
  linarith only [w,exp_pos u]

theorem overlap_cost {A N j H : ℕ} {u q : ℝ} (sz : A ≤ 2^j) (nz : A ≠ 0)
    (pj : 0 < j) (size : (j:ℝ) ≤ (exp u/(256*u))^2) (big : 4096 ≤ u)
    (hp : 0 < H) (inv : 1/(H:ℝ) ≤ 2*exp (-(exp u*q))) :
    ((smallPart A N H).card:ℝ) ≤ 2*(N:ℝ)*exp (toll u q) := by
  apply (overlap hp).trans
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  have k : 1/√(H:ℝ) ≤ 2*exp (-(exp u*q)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,mul_pow,sq_sqrt hh.le,one_pow,←exp_nat_mul,
      show (↑(2:ℕ):ℝ)*(-(exp u*q)/2) = -(exp u*q) by push_cast; ring]
    linarith only [inv,exp_pos (-(exp u*q))]
  rw [← mul_one_div]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg N))
    (half_weight sz nz pj size big) (by positivity) (by positivity)).trans
  rw [← mul_assoc, mul_comm (N:ℝ) (2:ℝ),mul_assoc (2*(N:ℝ)),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold toll
  linarith only [mul_nonneg (exp_pos u).le (sq_nonneg q)]

end
end SingleBase.Pom
