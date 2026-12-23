import ChenOrder

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

theorem asymptotic {k : ℕ} (p : 0 < k) {c : ℝ} (l : c < 0.34325) :
    ∀ᶠ X : ℕ in atTop, c * Drift.scale X ^ k * forecast X ≤ k.factorial * (duo k X).card := by
  let d := (100000*c/34325+1)/2
  have h : c < 0.34325*d := by unfold d;linarith
  have a : d < 1 := by unfold d;linarith
  have g := (tendsto_pow_atTop p.ne').comp Drift.scale_limit
  filter_upwards [before_scale k,rich k a,eventually_gt_atTop 1,
      g.eventually (eventually_ge_atTop (0.000002*k.factorial/(0.34325*d-c)))]
    with X u r x e
  have v := (div_le_iff₀ (sub_pos.mpr h)).mp e
  change _ ≤ Drift.scale X ^ k * _ at v
  have t : c * Drift.scale X ^ k ≤ k.factorial * (0.34325*volume k X - 0.000002) := by
    linarith only [v,r]
  refine (mul_le_mul_of_nonneg_right t (Moving.positive x).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)

theorem all_k (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    0.343248 * Drift.scale X ^ k * forecast X ≤ k.factorial * (duo k X).card := by
  rcases k with _|k
  · simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_mul] using chen
  exact asymptotic (by omega) (by norm_num)

theorem two_bins (k X : ℕ) :
    (duo k X).card = countAt X k + countAt X (k+1) := by
  have e : duo k X = ((primes X).filter fun p => degree p = k) ∪
      ((primes X).filter fun p => degree p = k+1) := by
    ext p
    have n := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
    rw [duo,Finset.mem_union,mem_filter,mem_filter,mem_filter,degree]
    by_cases m : p ∈ primes X <;> simp only [m,true_and,false_and,false_or]
    omega
  have d : Disjoint ((primes X).filter fun p => degree p = k)
      ((primes X).filter fun p => degree p = k+1) := by
    apply disjoint_left.mpr
    intro p a b
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  rw [e,card_union_of_disjoint d];rfl

theorem consecutive (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    0.343248 * Drift.scale X ^ k * forecast X / k.factorial ≤
      (countAt X k:ℝ) + countAt X (k+1) := by
  filter_upwards [all_k k] with X w
  rw [two_bins,Nat.cast_add] at w
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)),mul_comm _ (k.factorial:ℝ)]
  exact w

#print axioms asymptotic
#print axioms two_bins
#print axioms consecutive
end
end GapTwo.Chen
