module
public import VariableScreen

@[expose] public section


/-! Bound the half-power mass by splitting prime divisors at two heights.
Small primes pay by summing over all integers. Above that point we can use
log p as a weight, then use the logarithm of the base for the largest primes. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

theorem small_half {u : ℝ} (big : 8192 ≤ u) (S : Finset ℕ)
    (hs : ∀ p ∈ S, 0 < p ∧ log p < 3*u/2) :
    ∑ p ∈ S, (p:ℝ)^((1:ℝ)/2-1) ≤ exp u/(512*u) := by
  have up : 0 < u := by linarith
  let T := exp (3*u/2)
  have incl : S ⊆ Icc 1 ⌊T⌋₊ := by
    intro p hp
    have h := hs p hp
    exact mem_Icc.mpr ⟨h.1,Nat.le_floor ((log_le_iff_le_exp
      (by exact_mod_cast h.1)).mp h.2.le)⟩
  apply (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)).trans
  have b := (powers (by norm_num : (0:ℝ) < 1/2) (by norm_num) ⌊T⌋₊).trans
    (rpow_le_rpow (by positivity) (Nat.floor_le (show 0 ≤ T by unfold T; positivity))
      (by norm_num))
  have t : T^((1:ℝ)/2) = exp (3*u/4) := by
    unfold T
    rw [rpow_def_of_pos (exp_pos _),log_exp]
    ring_nf
  rw [t] at b
  apply (show _ ≤ 2*exp (3*u/4) by linarith only [b]).trans
  have c := pow_le_pow_right₀ (show 1 ≤ u by linarith) (by decide : 1 ≤ 3)
  rw [pow_one] at c
  have d : 1024*u ≤ exp (u/4) := by
    linarith only [c,reserve (show 2048 ≤ u/4 by linarith)]
  have e := mul_le_mul_of_nonneg_left d (exp_pos (3*u/4)).le
  rw [← exp_add,show 3*u/4+u/4 = u by ring] at e
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [e]

theorem middle_half {u : ℝ} (big : 8192 ≤ u) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 3*u/2 ≤ log p ∧ (p:ℝ) ≤ (exp u/512)^2) :
    ∑ p ∈ S, (p:ℝ)^((1:ℝ)/2-1) ≤ exp u/(128*u) := by
  have up : 0 < u := by linarith
  let T := (exp u/512)^2
  have incl : S ⊆ (⌊T⌋₊).primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p hp).2.2,(hs p hp).1⟩
  have a : (3*u/2) * (∑ p ∈ S, (p:ℝ)^((1:ℝ)/2-1)) ≤
      ∑ p ∈ (⌊T⌋₊).primesLE, log p * (p:ℝ)^((1:ℝ)/2-1) := by
    rw [mul_sum]
    apply (sum_le_sum (s:=S) (g:=fun p : ℕ => log p * (p:ℝ)^((1:ℝ)/2-1))
      (fun p h => mul_le_mul_of_nonneg_right (hs p h).2.1 (by positivity))).trans
    exact sum_le_sum_of_subset_of_nonneg incl fun p h _ =>
      mul_nonneg (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le)) (by positivity)
  have b := (prime_power (by norm_num : (0:ℝ) < 1/2) (by norm_num) ⌊T⌋₊).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (Nat.floor_le (show 0 ≤ T by unfold T; positivity)) (by norm_num)) (by norm_num))
  have t : T^((1:ℝ)/2) = exp u/512 := by
    unfold T
    rw [← sqrt_eq_rpow,sqrt_sq (by positivity)]
  rw [t] at b
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [a,b]

theorem large_half {A : ℕ} {u : ℝ} (nz : A ≠ 0) (big : 8192 ≤ u)
    (size : log A ≤ (exp u/256)^2) (S : Finset ℕ) (incl : S ⊆ A.primeFactors)
    (hs : ∀ p ∈ S, 3*u/2 ≤ log p ∧ (exp u/512)^2 < (p:ℝ)) :
    ∑ p ∈ S, (p:ℝ)^((1:ℝ)/2-1) ≤ exp u/(192*u) := by
  have up : 0 < u := by linarith
  have a : (3*u/2)*(exp u/512) * (∑ p ∈ S, (p:ℝ)^((1:ℝ)/2-1)) ≤
      ∑ p ∈ A.primeFactors, log p := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg incl
      (f:=fun p : ℕ => log p) (fun p h _ => log_nonneg
        (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_le)))
    apply sum_le_sum
    intro p hp
    have pp : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primeFactors.mp (incl hp)).1.pos
    have k : exp u/512 ≤ (p:ℝ)^((1:ℝ)/2) := by
      rw [← sqrt_eq_rpow]
      exact le_sqrt_of_sq_le (hs p hp).2.le
    apply le_trans _ (hs p hp).1
    rw [mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    apply (mul_le_mul_of_nonneg_right k (by positivity)).trans
    rw [← rpow_add pp]
    norm_num
  have b := log_multipliers (u:=log ((exp u/256)^2)) (Nat.pos_of_ne_zero nz)
    (by rwa [exp_log (by positivity)])
  rw [exp_log (by positivity)] at b
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (exp_pos u)
  linarith only [a,b]

theorem wide_half_weight {A : ℕ} {u : ℝ} (nz : A ≠ 0) (big : 8192 ≤ u)
    (size : log A ≤ (exp u/256)^2) :
    ∑ d ∈ A.divisors, (d:ℝ)^((1:ℝ)/2-1) ≤ exp (exp u/(16*u)) := by
  have up : 0 < u := by linarith
  apply (divisor_mass (by norm_num : (1:ℝ)/2 ≤ 1/2)).trans
  apply exp_le_exp.mpr
  let S := A.primeFactors.filter fun p : ℕ => ¬ log p < 3*u/2
  have hf : ∀ p ∈ S, p ∈ A.primeFactors ∧ 3*u/2 ≤ log p :=
    fun _ h => ⟨(mem_filter.mp h).1,not_lt.mp (mem_filter.mp h).2⟩
  have a := small_half big (A.primeFactors.filter fun p : ℕ => log p < 3*u/2) (fun p h =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos,(mem_filter.mp h).2⟩)
  have b := middle_half big (S.filter fun p : ℕ => (p:ℝ) ≤ (exp u/512)^2) (fun p h =>
    ⟨(Nat.mem_primeFactors.mp (hf _ (mem_filter.mp h).1).1).1,
      (hf _ (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)
  have c := large_half nz big size (S.filter fun p : ℕ => ¬ (p:ℝ) ≤ (exp u/512)^2)
    (fun p h => (hf _ (mem_filter.mp h).1).1)
    (fun p h => ⟨(hf _ (mem_filter.mp h).1).2,not_le.mp (mem_filter.mp h).2⟩)
  rw [← sum_filter_add_sum_filter_not A.primeFactors (fun p : ℕ => log p < 3*u/2),
    ← sum_filter_add_sum_filter_not S (fun p : ℕ => (p:ℝ) ≤ (exp u/512)^2)]
  apply (mul_le_mul_of_nonneg_left (add_le_add a (add_le_add b c)) (by norm_num : (0:ℝ) ≤ 4)).trans
  field_simp
  linarith only [exp_pos u]

end
end SingleBase.Pom
