import MultiBill

namespace GapTwo.Multi
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
open GapTwo.Composite
noncomputable section

def critical (a y : ℝ) := allowance a y * a / 2

theorem split_level {a : ℝ} (p : 0 < a) (y : ℝ) :
    critical a y = y*a/2 + 0.34325*((full 0 a+generator 1 a)/2) := by
  rw [critical,allowance]
  field_simp

theorem partial_cost {X n : ℕ} {a : ℝ} (p : 0 < a) (v : 1 < n) (h : 1<X)
    (l : 0 < Drift.scale X) (u : a/Drift.scale X ≤ 1) :
    (∑ i ∈ range n, (request X (i+1):ℝ)*wt (a/Drift.scale X) (i+2)) ≤
      0.34325*((full 0 a+generator 1 a)/2)*resolution X + n*(a/Drift.scale X) := by
  refine (paid_sum h l (by positivity) u).trans ?_
  rw [main_cost l]
  have e := below_full p 0 n
  have r : subtotal 1 a n < generator 1 a := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact subtotal_lt 1 k p
  have w : 0 < resolution X := div_pos (Moving.positive h) l
  gcongr

theorem labeled {X : ℕ} {a A y : ℝ} (x : ℝ) (e : 2 < depth X) (g : request X 1 ≤ request X 2)
    (b : 1<X) (q : 0 ≤ y) (p : 0 < a) (c : a ≤ A)
    (l : A < Drift.scale X) (h : 4*(depth X:ℝ) ≤ Drift.scale X) :
    (∑ i ∈ range (depth X+1), (stock X x y i:ℝ)*wt (a/Drift.scale X) i) +
       0.34325*(7/8)*a^3*(resolution X/Drift.scale X) ≤ critical a y*resolution X + A := by
  obtain ⟨n,j⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth X ≠ 0)
  have w := p.trans (c.trans_lt l)
  have r := first_round b q w p.le
  have t := partial_cost (n:=n) p (by omega) b w ((div_le_one w).mpr (c.trans l.le))
  have z := mul_le_mul_of_nonneg_right (Nat.le_ceil (Profile.target X 1))
    (bounds (by positivity : 0 ≤ a/Drift.scale X) 3).1
  rw [rebate_three w] at z
  have f : a/Drift.scale X + n*(a/Drift.scale X) ≤ A := by
    rw [←one_add_mul,←mul_div_assoc,div_le_iff₀ w]
    have h' : 1+(n:ℝ) ≤ Drift.scale X := by rw [j,Nat.cast_succ] at h; linarith
    exact (mul_le_mul h' c p.le w.le).trans_eq (mul_comm _ _)
  rw [split_level p,add_mul]
  have u := schedule j e g x y (a/Drift.scale X)
  change _ ≤ (request X 1:ℝ) * _ at z
  linarith only [u,z,r,t,f]

#print axioms split_level
#print axioms partial_cost
#print axioms labeled
end
end GapTwo.Multi
