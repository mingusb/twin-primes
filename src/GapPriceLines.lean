import GapPriceTable
import GapProjection

/-! Extend the discrete price certificate across each entire interval.
The right-hand side vanishes with the retained length. -/
namespace PrimeWindows.Gap.Projection
open Finset
noncomputable section

def X : ℝ := 0.2628609
def Y : ℝ := 0.2866
def innerRate : ℝ := 0.106504069
def outerRate : ℝ := 0.212758090
def edge (i : ℕ) : ℝ := ((i-1:ℕ):ℝ) * 0.2866 / 3477

theorem extend {a h l s b : ℝ} (l0 : 0 ≤ l) (ls : l ≤ s) (nn : 0 ≤ b)
    (cap : a*(h-l) ≤ b*l) : max 0 a*(h-s) ≤ b*s := by
  rcases le_total a 0 with e|e
  · rw [max_eq_left e, zero_mul]
    exact mul_nonneg nn (l0.trans ls)
  rw [max_eq_right e]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ls h) e).trans
    (cap.trans (mul_le_mul_of_nonneg_left ls nn))

theorem inner_line {i z : ℕ} {s : ℝ} (h : check i z = true)
    (hi : i ≤ 3189) (lo : edge i ≤ s) :
    max 0 ((z:ℝ)/10^20+1-1/theta)*(X-s) ≤ innerRate*s := by
  have u : (i-1)*2866000 ≤ 2628609*3477 := by omega
  simp only [check,ite_eq_left hi,decide_eq_true_eq] at h
  have cast := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub u,Nat.cast_pow,Nat.cast_ofNat] at cast
  apply extend (by unfold edge; positivity) lo (by norm_num [innerRate])
  unfold edge X theta innerRate
  linarith only [cast]

theorem outer_line {i z : ℕ} {s : ℝ} (h : check i z = true)
    (hi : 3189 < i) (top : i ≤ 3477) (lo : edge i ≤ s) :
    max 0 ((z:ℝ)/10^20-theta)*(Y-s) ≤ outerRate*s := by
  have u : (i-1)*2866000 ≤ 2866000*3477 := by omega
  simp only [check,ite_eq_right (not_le.mpr hi),decide_eq_true_eq] at h
  have cast := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub u,Nat.cast_pow,Nat.cast_ofNat] at cast
  apply extend (by unfold edge; positivity) lo (by norm_num [outerRate])
  unfold edge Y theta outerRate
  linarith only [cast]

theorem use_inner {i : ℕ} {s : ℝ} (lo : 2588 ≤ i) (hi : i ≤ 3189) (step : edge i ≤ s) :
    max 0 ((↑(prices[i-2588]'(by rw [printed.1]; omega)):ℝ)/10^20+1-1/theta)*(X-s) ≤
      innerRate*s :=
  inner_line (charged i lo (by omega)) hi step

theorem use_outer {i : ℕ} {s : ℝ} (lo : 3190 ≤ i) (hi : i ≤ 3477) (step : edge i ≤ s) :
    max 0 ((↑(prices[i-2588]'(by rw [printed.1]; omega)):ℝ)/10^20-theta)*(Y-s) ≤
      outerRate*s :=
  outer_line (charged i (by omega) hi) lo hi step

theorem split_support {i : ℕ} (hi : 3190 ≤ i) : X < edge i := by
  have l : (3189:ℝ) ≤ ((i-1:ℕ):ℝ) := by exact_mod_cast show 3189 ≤ i-1 by omega
  unfold X edge
  linarith

#print axioms use_inner
#print axioms use_outer
#print axioms split_support

end
end PrimeWindows.Gap.Projection
