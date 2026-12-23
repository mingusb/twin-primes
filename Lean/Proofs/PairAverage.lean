module
public import PairDistance

@[expose] public section


/-! Exact mean distance between independent uniform exponent choices,
with the diagonal retained throughout. -/
namespace PrimeWindows.Benchmark.Rectangle
open Finset RemainderPairs ShiftTest.Facts.Fixed
noncomputable section

theorem triangular (n : ℕ) : 2*(∑ i ∈ range n, i) + n = n^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; nlinarith only [ih]

theorem distance_row (n : ℕ) :
    2*(∑ i ∈ range n, delta n i) = n*(n+1) := by
  have a : (∑ i ∈ range n, delta n i) + (∑ i ∈ range n, i) = n*n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n, n := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        unfold delta
        omega
      _ = _ := by simp
  nlinarith only [a, triangular n]

theorem distance (n : ℕ) :
    3*(∑ i ∈ range n, ∑ j ∈ range n, delta i j) + n = n^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (∑ i ∈ range n, delta i n) = ∑ i ∈ range n, delta n i := by
      apply sum_congr rfl
      intro i _
      unfold delta
      omega
    rw [sum_range_succ]
    simp only [sum_range_succ,sum_add_distrib,h,show delta n n = 0 by simp [delta]]
    nlinarith only [ih,distance_row n]

theorem mean (a b : ℕ) :
    3*(∑ z ∈ grid2 a b, ∑ y ∈ grid2 a b, charge z y) ≤ (5*a+8*b)*(a*b)^2 := by
  have eq : (∑ z ∈ grid2 a b, ∑ y ∈ grid2 a b, charge z y) =
      b*(b*(5*(∑ i ∈ range a, ∑ j ∈ range a, delta i j))) +
      a*(a*(8*(∑ i ∈ range b, ∑ j ∈ range b, delta i j))) := by
    simp only [grid2,charge,Finset.sum_product,sum_add_distrib,sum_const,
      smul_eq_mul,card_range,← mul_sum]
    ring
  rw [eq]
  nlinarith only [Nat.mul_le_mul_left (5*b^2)
    (show 3*(∑ i ∈ range a, ∑ j ∈ range a, delta i j) ≤ a^3 from
      (Nat.le_add_right _ a).trans_eq (distance a)),
    Nat.mul_le_mul_left (8*a^2) (show 3*(∑ i ∈ range b, ∑ j ∈ range b, delta i j) ≤ b^3 from
      (Nat.le_add_right _ b).trans_eq (distance b))]

def counted (S : Finset ℕ) (x y : ℕ) :=
  S.filter fun r => x ≠ y ∧ x % r = y % r

theorem interchange (W S : Finset ℕ) :
    ∑ p ∈ S, (pairs W p).card = ∑ x ∈ W, ∑ y ∈ W, (counted S x y).card := by
  simp only [pairs,counted,Finset.sum_product,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem cost {L : ℕ} {S : Finset ℕ} (a b : ℕ) (l : 3 < 2^L)
    (large : ∀ p ∈ S, Nat.Prime p ∧ 2^L ≤ p) :
    15*(L*(∑ p ∈ S, (pairs (dict a b) p).card)) ≤ (5*a+8*b)*(a*b)^2 := by
  have localCost (z y : Pt) : 5*(L*(counted S (val z) (val y)).card) ≤ charge z y := by
    apply le_trans _ (power_cost z y L)
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro p hp
    obtain ⟨m,h,e⟩ := mem_filter.mp hp
    obtain ⟨pr,lo⟩ := large p m
    exact reduced_delta pr lo (l.trans_le lo) h e
  rw [interchange,show 15 = (3:ℕ)*5 by rfl,mul_assoc]
  apply le_trans _ (mean a b)
  apply Nat.mul_le_mul_left
  simp only [dict,Finset.sum_image inject.injOn,mul_sum]
  exact sum_le_sum fun z _ => sum_le_sum fun y _ => localCost z y

#print axioms distance
#print axioms mean
#print axioms cost
end
end PrimeWindows.Benchmark.Rectangle
