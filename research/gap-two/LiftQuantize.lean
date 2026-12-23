import LiftCollision

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def nearest (a : ℕ → ℝ) (j : ℕ) := ⌊a j + 1/2⌋₊

theorem nearest_error {a : ℕ → ℝ} (p : ∀ j, 0 ≤ a j) (j : ℕ) :
    |(nearest a j:ℝ) - a j| ≤ 1/2 := by
  unfold nearest
  rw [abs_le]
  constructor
  · linarith only [Nat.lt_floor_add_one (a j + 1/2)]
  · linarith only [Nat.floor_le (show 0 ≤ a j + 1/2 by linarith only [p j])]

theorem nearest_one {a : ℕ → ℝ} (p : a 0 = 1) : nearest a 0 = 1 := by
  rw [nearest,p]
  exact (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)

theorem nearest_population {n : ℕ} {a : ℕ → ℝ} (p : ∀ j, 0 ≤ a j) (y : a 0 = 1) :
    (∑ j ∈ range (n+1), (nearest a j:ℝ)) ≤ (∑ j ∈ range (n+1), a j) + (n:ℝ)/2 := by
  rw [sum_range_succ',sum_range_succ',nearest_one y,y]
  have b := sum_le_sum (s:=range n) (fun j _ =>
    show (nearest a (j+1):ℝ) ≤ a (j+1) + 1/2 by
      linarith only [(abs_le.mp (nearest_error p (j+1))).2])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at b
  push_cast
  linarith

theorem nearest_reading {n : ℕ} {a : ℕ → ℝ} {t : ℝ} (p : ∀ j, 0 ≤ a j) (y : a 0 = 1)
    (u : 0 ≤ t) (v : t ≤ 1) (root : poly n a (-t) = 0) :
    |(1-t)*poly n (fun j => (nearest a j:ℝ)) (-t)| ≤ t/2 := by
  have e : poly n (fun j => (nearest a j:ℝ)) (-t) =
      ∑ j ∈ range n, ((nearest a (j+1):ℝ)-a (j+1))*(-t)^(j+1) := by
    conv_lhs => rw [←sub_zero (poly _ _ _),←root]
    rw [poly,poly,←sum_sub_distrib,sum_range_succ',y,nearest_one y]
    simp only [sub_mul,Nat.cast_one,sub_self,add_zero]
  have d : |poly n (fun j => (nearest a j:ℝ)) (-t)| ≤
      ∑ j ∈ range n, 1/2*t^(j+1) := by
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg u]
    exact mul_le_mul_of_nonneg_right (nearest_error p _) (pow_nonneg u _)
  have f : (1-t)*(∑ j ∈ range n, 1/2*t^(j+1)) = (t-t^(n+1))/2 := by
    clear d e root
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ t (n+1)]
      ring
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr v)]
  refine (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr v)).trans ?_
  rw [f]
  linarith only [pow_nonneg u (n+1)]

#print axioms nearest_population
#print axioms nearest_reading
end
end GapTwo.Lift
