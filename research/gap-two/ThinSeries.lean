import ThinAll

/-! Add every multiplicity. The bound is uniform over discounts
r = r(X) with 0 ≤ r log log X ≤ 1/8. -/
namespace GapTwo.Thin
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def fine (r : ℝ) (k : ℕ) := (k-2:ℕ) * r^(k-1)
def stop (X : ℕ) := (∑ p ∈ primes X, cardFactors (p+2))+1

theorem decomposition (r : ℝ) (X : ℕ) :
    ((Soft.twins X).card:ℝ) - Soft.score r X =
      ∑ k ∈ range (stop X), ((exactCount X k).card:ℝ) * fine r k := by
  have i : ∀ p ∈ primes X, cardFactors (p+2) ∈ range (stop X) := by
    intro p m
    exact mem_range.mpr (Nat.lt_succ_of_le
      (single_le_sum (f:=fun q => cardFactors (q+2)) (fun _ _ => Nat.zero_le _) m))
  rw [Soft.twins,←sum_boole,Soft.score,Tail.total,←sum_sub_distrib]
  have h := sum_fiberwise_of_maps_to' (g:=fun p => cardFactors (p+2)) i (fine r)
  simp only [sum_const,nsmul_eq_mul] at h
  unfold exactCount
  rw [h]
  apply sum_congr rfl
  intro p _
  simp only [←cardFactors_eq_one_iff_prime]
  have v := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  generalize cardFactors (p+2) = k at v ⊢
  by_cases a : k = 1
  · subst k
    norm_num [fine,Soft.weight]
  rw [if_neg a,Soft.weight,fine,Nat.cast_sub (show 2 ≤ k by omega)]
  push_cast
  ring

theorem geometric {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1/8) (j : ℕ) :
    ((j:ℝ)+11)*((j:ℝ)+1)*u^j ≤ 11 * (1/2:ℝ)^j := by
  have v : (j:ℝ) + 1 ≤ (2:ℝ)^j := by
    simpa [add_comm,one_add_one_eq_two] using one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) j
  have t : (j:ℝ)+11 ≤ 11 * (2:ℝ)^j := by linarith only [v,Nat.cast_nonneg (α:=ℝ) j]
  refine (mul_le_mul (mul_le_mul t v (by positivity) (by positivity))
    (pow_le_pow_left₀ a b j) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc (11:ℝ),mul_assoc (11:ℝ),←mul_pow,←mul_pow]
  norm_num

theorem one_band {X : ℕ} {r A : ℝ} (h : 0 < A) (x : 1 < X) (l : 0 < Drift.scale X)
    (a : 0 ≤ r) (b : r * Drift.scale X ≤ 1/8) (k : ℕ)
    (v : ((exactCount X k).card:ℝ) ≤ cap A X k) :
    ((exactCount X k).card:ℝ) * fine r k ≤
      (88*A*forecast X*(r*Drift.scale X)^2) * (1/2:ℝ)^k := by
  have p := Moving.positive x
  by_cases w : k ≤ 2
  · rw [fine,Nat.sub_eq_zero_of_le w,Nat.cast_zero,zero_mul,mul_zero]
    positivity
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  have t := mul_le_mul_of_nonneg_right (geometric (mul_nonneg a l.le) b j)
    (show 0 ≤ A * forecast X * (r*Drift.scale X)^2 by positivity)
  refine (mul_le_mul_of_nonneg_right v (by unfold fine;positivity)).trans ?_
  rw [cap,fine,show j+3-2=j+1 by omega,show j+3-1=j+2 by omega]
  push_cast
  simp only [pow_add,mul_pow] at t ⊢
  linarith only [t]

theorem bound : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r →
    r * Drift.scale X ≤ 1/8 →
    ((Soft.twins X).card:ℝ) - Soft.score r X ≤ A * forecast X * (r*Drift.scale X)^2 := by
  obtain ⟨A,h,t⟩ := each
  refine ⟨176*A,by positivity,?_⟩
  filter_upwards [t,Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1]
    with X d l x
  intro r a b
  have p := Moving.positive x
  rw [decomposition]
  refine (sum_le_sum (s:=range (stop X)) (fun k _ => one_band h x l a b k (d k))).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)).trans_eq (by ring)

#print axioms decomposition
#print axioms bound
end
end GapTwo.Thin
