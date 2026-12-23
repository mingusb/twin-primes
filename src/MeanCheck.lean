import FixedShiftCheck

/-! Even summatory size x + O(1) does not imply growth at shift two. -/
namespace FixedShiftCheck
open Finset
noncomputable section

def g (n : ℕ) := 4 * f n
def big (n : ℕ) : ℝ := if n % 4 = 0 then 4 else 0

theorem big_count (x : ℕ) : (∑ n ∈ Icc 1 x, big n) = 4 * ((x/4:ℕ):ℝ) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h : Icc 1 (x+1) = insert (x+1) (Icc 1 x) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [h,sum_insert (by simp),ih,big]
    split
    · rw [show (x+1)/4 = x/4+1 by omega]
      push_cast
      ring
    · rw [show (x+1)/4 = x/4 by omega]
      ring

theorem mean (x : ℕ) (hx : 1 ≤ x) :
    (x:ℝ)-3 ≤ (∑ n ∈ Icc 1 x, g n) ∧ (∑ n ∈ Icc 1 x, g n) < (x:ℝ)+2 := by
  have low := inner_bound (x/4) (x+1) (by omega)
  rw [Nat.add_sub_cancel] at low
  have num : (x:ℝ) ≤ 4 * ((x/4:ℕ):ℝ) + 3 := by
    exact_mod_cast (show x ≤ 4*(x/4)+3 by omega)
  have num' : 4 * ((x/4:ℕ):ℝ) ≤ (x:ℝ) := by
    exact_mod_cast (show 4*(x/4) ≤ x by omega)
  constructor
  · unfold g
    rw [← mul_sum]
    linarith
  let a : ℕ → ℝ := fun n => -(1/((n:ℝ)+1))
  have eq (n : ℕ) : small n = a (n+1) - a n := by
    unfold small a
    push_cast
    field_simp
    ring
  have j (n : ℕ) (_ : n ∈ Icc 1 x) : g n ≤ big n + 4*(a (n+1)-a n) := by
    rw [← eq]
    unfold g big f
    split
    · have sn : 0 < small n := by unfold small; positivity
      linarith
    · linarith
  have s := sum_le_sum j
  rw [sum_add_distrib,big_count,← mul_sum,sum_Icc_sub hx a] at s
  have neg : a (x+1) < 0 := by unfold a; exact neg_neg_of_pos (by positivity)
  have t : a 1 = -(1/2) := by norm_num [a]
  linarith only [neg,s,t,num']

theorem pairs_g (x : ℕ) : pairs g x = 16 * pairs f x := by
  unfold pairs
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold g
  ring

theorem total_g (x : ℕ) : total g x = 16 * total f x := by
  unfold total
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  unfold g
  rw [← mul_sum]
  ring

theorem positive_g (n : ℕ) : 0 < g n := mul_pos (by norm_num) (bounds n).1

theorem bounded_pairs (x : ℕ) (hx : 1 ≤ x) : 0 < pairs g x ∧ pairs g x < 8 := by
  rw [pairs_g]
  obtain ⟨u,v⟩ := pair_bound hx
  constructor <;> linarith

theorem normalized_failure (C : ℝ) (hc : 0 < C) (start : ℕ) :
    ∃ x : ℕ, start < x ∧ 0 < pairs g x ∧
      pairs g x < 1 / (C * x) * total g x := by
  obtain ⟨x,hx,u,v⟩ := fails C hc start
  refine ⟨x,hx,(bounded_pairs x (by omega)).1,?_⟩
  rw [pairs_g,total_g]
  linarith only [mul_lt_mul_of_pos_left v (by norm_num : (0:ℝ)<16)]

#print axioms mean
#print axioms positive_g
#print axioms bounded_pairs
#print axioms normalized_failure
end
end FixedShiftCheck
