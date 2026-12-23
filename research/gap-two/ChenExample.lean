import ChenScore

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

def demo (t : ℝ) := 1 + 112*t + 88*t^3

theorem demonstration :
    demo (1/2) = 68 ∧ demo (1/4) = 243/8 ∧ demo (1/8) = 971/64 ∧
    extrapolate demo 1 (1/2) = -29/4 ∧ extrapolate demo 1 (1/4) = -1/32 ∧
    extrapolate demo 2 (1/2) = 19/8 ∧
    (extrapolate demo 2 (1/2) - miss 2 (1/2)*204) / (1 - miss 2 (1/2)) ≤ 0 ∧
    demand 1 3 (1/2) 0 (delta demo 1 (1/2)) (delta demo 1 (1/4)) = 112 ∧
    (extrapolate demo 2 (1/2) - miss 2 (1/2)*(204-112)) /
      (1 - miss 2 (1/2)) = 20/21 := by
  norm_num [demo,extrapolate,miss,tri,demand,delta,factorCost,ceiling,atom,Lift.residual]

def matched (s : Finset ℕ) (N : ℕ → ℕ) : Prop :=
  0 ∈ s ∧ (∑ j ∈ s, N j) ≤ 204 ∧ reading s N (1/2) = 68 ∧
    reading s N (1/4) = 243/8 ∧ reading s N (1/8) = 971/64

theorem unit_three (j : ℕ) :
    20*(1/2:ℝ)^j - 116*(1/4)^j + 160*(1/8)^j - 1 ≤ if j = 0 then 63 else 0 := by
  by_cases l : j < 4
  · interval_cases j <;> norm_num
  have q : (1/2:ℝ)^j ≤ 1/16 := by
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 4 ≤ j by omega)).trans_eq (by norm_num)
  let t := (1/2:ℝ)^j
  change t ≤ _ at q
  have n := mul_nonneg (mul_nonneg (show 0 ≤ 1-2*t by linarith)
    (show 0 ≤ 1-8*t by linarith)) (show 0 ≤ 1-10*t by linarith)
  rw [if_neg (by omega : j ≠ 0),show (1/4:ℝ)=(1/2)^2 by norm_num,
    show (1/8:ℝ)=(1/2)^3 by norm_num,←pow_mul,←pow_mul,mul_comm 2 j,mul_comm 3 j,
    pow_mul,pow_mul]
  unfold t at n
  linarith only [n]

theorem necessary {s : Finset ℕ} {N : ℕ → ℕ} (m : matched s N) :
    N 0 = 1 ∨ N 0 = 2 := by
  obtain ⟨h,p,a,b,c⟩ := m
  have e : ((∑ j ∈ s, N j:ℕ):ℝ) ≤ 204 := by exact_mod_cast p
  have u := (histogram_bias 2 h e (by norm_num : (0:ℝ) ≤ 1/2) le_rfl (by norm_num)).1
  have r : extrapolate (reading s N) 2 (1/2) = 19/8 := by
    simp only [extrapolate,show (1/2:ℝ)/2 = 1/4 by norm_num,show (1/4:ℝ)/2=1/8 by norm_num,a,b,c]
    norm_num
  rw [r] at u
  have k : 20*reading s N (1/2) - 116*reading s N (1/4) + 160*reading s N (1/8) -
      ∑ j ∈ s, (N j:ℝ) ≤ 63 * N 0 := by
    rw [show 63 * (N 0:ℝ) = ∑ j ∈ s, if j = 0 then 63 * (N j:ℝ) else 0 by simp [h]]
    simp only [reading,Finset.mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_le_sum (fun j _ => ?_)
    have t := mul_le_mul_of_nonneg_right (unit_three j) (Nat.cast_nonneg (α:=ℝ) (N j))
    split_ifs at * <;> linarith only [t]
  rw [Nat.cast_sum] at e
  have v : 0 < (N 0:ℝ) := by linarith only [e,k,a,b,c]
  have w : (N 0:ℝ) < 3 := by linarith only [u]
  have y := (Nat.cast_pos (α:=ℝ)).mp v
  have z : N 0 < 3 := by exact_mod_cast w
  omega

theorem sharp_three (d : ℕ) :
    (∃ s N, matched s N ∧ N 0 = d) ↔ d = 1 ∨ d = 2 := by
  constructor
  · rintro ⟨s,N,h,rfl⟩
    exact necessary h
  rintro (rfl|rfl)
  · refine ⟨range 4,(fun i => if i=0 then 1 else if i=1 then 112 else if i=3 then 88 else 0),?_,rfl⟩
    norm_num [matched,reading,sum_range_succ]
  refine ⟨range 4,(fun i => if i=0 then 2 else if i=1 then 98 else if i=2 then 56 else 24),?_,rfl⟩
  norm_num [matched,reading,sum_range_succ]

#print axioms demonstration
#print axioms sharp_three
end
end GapTwo.Chen
