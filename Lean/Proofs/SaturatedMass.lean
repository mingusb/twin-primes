module
public import Saturate

@[expose] public section

namespace SingleBase.Pom.Saturate
open Finset Real
noncomputable section
set_option maxHeartbeats 2200000

theorem low {u : ℝ} (big : 81920 ≤ u) (S : Finset ℕ)
    (hs : ∀ p ∈ S, 0 < p ∧ log p < 39*u/20) :
    ∑ p ∈ S, (p:ℝ)^((1:ℝ)/2-1) ≤ exp u/(8192*u) := by
  have up : 0 < u := by linarith
  let T := exp (39*u/20)
  have incl : S ⊆ Icc 1 ⌊T⌋₊ := by
    intro p hp
    have h := hs p hp
    exact mem_Icc.mpr ⟨h.1,Nat.le_floor ((log_le_iff_le_exp
      (by exact_mod_cast h.1)).mp h.2.le)⟩
  apply (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)).trans
  have b := (powers (by norm_num : (0:ℝ) < 1/2) (by norm_num) ⌊T⌋₊).trans
    (rpow_le_rpow (by positivity) (Nat.floor_le (show 0 ≤ T by unfold T; positivity))
      (by norm_num))
  have t : T^((1:ℝ)/2) = exp (39*u/40) := by
    unfold T
    rw [rpow_def_of_pos (exp_pos _),log_exp]
    ring_nf
  rw [t] at b
  apply (show _ ≤ 2*exp (39*u/40) by linarith only [b]).trans
  have c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 81920) big 2) up.le
  have d : 16384*u ≤ exp (u/40) := by
    nlinarith only [up,c,reserve (show 2048 ≤ u/40 by linarith)]
  have e := mul_le_mul_of_nonneg_left d (exp_pos (39*u/40)).le
  rw [← exp_add,show 39*u/40+u/40 = u by ring] at e
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [e]


def cost (u : ℝ) (p : ℕ) := (if log p < 39*u/20 then 4 else 1.001) * half p

theorem high_discount {p : ℕ} (hp : p.Prime) {u : ℝ} (hu : 81920 ≤ u)
    (hi : 39*u/20 ≤ log p) : half p ≤ 1/1001 := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold half
  rw [rpow_def_of_pos pp]
  have e : 1001 ≤ exp (-(log p * (1/2-1))) := by
    linarith only [hu,hi,add_one_le_exp (-(log p * (1/2-1)))]
  rw [exp_neg,inv_eq_one_div] at e
  linarith only [(le_div_iff₀ (exp_pos _)).mp e]

theorem paid {p : ℕ} (hp : p.Prime) {u : ℝ} (hu : 81920 ≤ u) :
    1 ≤ (1-half p)*(cost u p+1) := by
  have n : 0 ≤ half p := by unfold half; positivity
  have k := prime_discount hp (by norm_num : (1:ℝ)/2 ≤ 1/2)
  change half p ≤ 3/4 at k
  unfold cost
  split
  · nlinarith only [mul_nonneg n (sub_nonneg.mpr k)]
  · rename_i h
    nlinarith only [mul_nonneg n (sub_nonneg.mpr (high_discount hp hu (le_of_not_gt h)))]

theorem high_sum {A : ℕ} (pos : 0 < A) {u : ℝ}
    (hu : 81920 ≤ u) (size : log A ≤ (exp u/20)^2)
    {S : Finset ℕ} (inc : S ⊆ A.primeFactors) (large : ∀ p ∈ S, 39*u/20 ≤ log p) :
    ∑ p ∈ S, half p ≤ exp u/(16.4*u) := by
  let M := (exp u / 20)^2/1.39
  let N := ⌈M⌉₊
  have le : log A ≤ (N:ℝ)*1.39 := by
    apply size.trans
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<1.39)).mp (Nat.le_ceil M)
  have hi : (N:ℝ) < M+1 := Nat.ceil_lt_add_one (by unfold M; positivity)
  have sq : (10^4:ℝ) ≤ exp u := by linarith only [hu,add_one_le_exp u]
  have val : √(N:ℝ) ≤ exp u/23.5 := by
    apply (sqrt_le_iff.mpr)
    refine ⟨by positivity,?_⟩
    unfold M at hi
    rw [show (exp u/20)^2/1.39 = exp u ^ 2 / 556 by ring] at hi
    rw [show (exp u/23.5)^2 = (exp u)^2 * 4 / 2209 by ring]
    linarith only [hi,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^4) sq 2]
  have a : (39*u/20)*∑ p ∈ S, half p ≤ 2.78*√(N:ℝ) := by
    rw [mul_sum]
    exact le_trans (sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (large p hp)
      (by unfold half; positivity)) (front pos inc le)
  apply (le_div_iff₀ (by linarith : (0:ℝ)<16.4*u)).mpr
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<23.5)] at val
  linarith only [a,val,exp_pos u]

theorem half_price {A : ℕ} (pos : 0 < A) {u : ℝ}
    (hu : 81920 ≤ u) (size : log A ≤ (exp u/20)^2) :
    ∑ d ∈ A.divisors, (d:ℝ)^((1:ℝ)/2-1) ≤ exp (exp u/(16*u)) := by
  have a := price (r:=(1:ℝ)/2) (s:=A.primeFactors) (t:=A.divisors)
    (c:=cost u) (by norm_num) (fun _ h => (Nat.mem_primeFactors.mp h).1)
    (fun _ h => paid (Nat.mem_primeFactors.mp h).1 hu)
  have cover (n : ℕ) (h : n ∈ A.divisors) : n ≠ 0 ∧ n.primeFactors ⊆ A.primeFactors := by
    obtain ⟨d,nz⟩ := Nat.mem_divisors.mp h
    exact ⟨ne_zero_of_dvd_ne_zero nz d, Nat.primeFactors_mono d nz⟩
  apply (a cover).trans
  apply exp_le_exp.mpr
  let P := fun p : ℕ => log p < 39*u/20
  let S := A.primeFactors.filter P
  let T := A.primeFactors.filter fun p => ¬ P p
  have sm := low hu S (fun _ h =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos,(mem_filter.mp h).2⟩)
  have bg := high_sum pos hu size (S:=T) (filter_subset _ _)
    (fun _ h => le_of_not_gt (mem_filter.mp h).2)
  have se : ∑ p ∈ S, cost u p = 4*∑ p ∈ S, half p := by
    rw [mul_sum]
    exact sum_congr rfl fun _ h => by unfold cost; rw [ite_eq_left (mem_filter.mp h).2]
  have te : ∑ p ∈ T, cost u p = 1.001*∑ p ∈ T, half p := by
    rw [mul_sum]
    exact sum_congr rfl fun _ h => by unfold cost; rw [ite_eq_right (mem_filter.mp h).2]
  rw [← sum_filter_add_sum_filter_not A.primeFactors P, se,te]
  apply (add_le_add (mul_le_mul_of_nonneg_left sm (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left bg (by norm_num : (0:ℝ) ≤ 1.001))).trans
  have up : 0 < u := by linarith
  field_simp
  linarith only [exp_pos u]


end
end SingleBase.Pom.Saturate
