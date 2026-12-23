import LiftHide

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

/-- Reciprocal of the worst charge for n observations when n > 0. -/
def volume (n : ℕ) (r : ℝ) := ∏ i ∈ range n, ((2:ℝ)^i/r)

theorem vol_pos {r : ℝ} (p : 0 < r) (n : ℕ) : 0 < volume n r :=
  prod_pos (fun _ _ => by positivity)

theorem vol_price {r : ℝ} (p : 0 < r) (n : ℕ) :
    miss n r * volume n r = r/2^n := by
    induction n with
    | zero => simp [volume,miss,tri]
    | succ n ih =>
      have j : miss (n+1) r = miss n r * (r/2^(n+1)) := by
        rw [miss,miss,tri,pow_add (2:ℝ),pow_succ r (n+1),div_mul_div_comm]
      have o : volume (n+1) r = volume n r * (2^n/r) := prod_range_succ _ _
      rw [j,o,mul_mul_mul_comm,ih]
      field_simp
theorem vol_big {r : ℝ} (p : 0 < r) (h : r ≤ 1/5) (n : ℕ) :
    (n:ℝ)+1 ≤ volume n r := by
  induction n with
  | zero => simp [volume]
  | succ n ih =>
    have u : (2:ℝ) ≤ (2:ℝ)^n / r := by
      rw [le_div_iff₀ p]
      linarith only [h,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]
    rw [volume,prod_range_succ]
    refine le_trans ?_ (mul_le_mul ih u (by norm_num) (vol_pos p _).le)
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) n]

theorem overhead {r : ℝ} (a : 0 < r) (b : r ≤ 1/5) (n : ℕ) :
    (∏ i ∈ range n, (1 + r/2^i)) * (1+1/2^n) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_range_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg (fun _ _ => by positivity))) ih
    rw [pow_succ]
    have t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)
    have l := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (2:ℝ)^n)
    field_simp
    linarith only [t,l,b]

theorem hide_price {r : ℝ} (a : 0 < r) (b : r ≤ 1/5) (n : ℕ) :
    hideCost n (1/r) ≤ 3*volume n r := by
  have h : (∏ i ∈ range n, (1+2^i*(1/r))) =
      (∏ i ∈ range n, (1+r/2^i))*volume n r := by
    rw [volume,←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    field_simp
    ring
  have d : (∏ i ∈ range n, (1+r/2^i)) ≤ 2 :=
    le_trans (le_mul_of_one_le_right (prod_nonneg (fun _ _ => by positivity))
      (le_add_of_nonneg_right (by positivity))) (overhead a b n)
  rw [hideCost,h]
  linarith only [mul_le_mul_of_nonneg_right d (vol_pos a n).le,vol_big a b n,vol_pos a n]

#print axioms vol_price
#print axioms hide_price
end
end GapTwo.Lift
