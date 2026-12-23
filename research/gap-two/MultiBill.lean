import MultiWeights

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

theorem schedule {X n : ℕ} (e : depth X = n+1) (h : 2 < depth X)
    (k : request X 1 ≤ request X 2) (x y t : ℝ) :
    (∑ i ∈ range (depth X+1), (stock X x y i:ℝ) * wt t i) + (request X 1:ℝ) * wt t 3 =
    (rounded X y:ℝ)*wt t 1 + ∑ j ∈ range n, (request X (j+1):ℝ) * wt t (j+2) := by
  have g := Profile.adjust (m:=0) h (fun i => wt t (i+1)) k
  rw [e,sum_range_succ',sum_range_succ' (f:=fun i => (request X i:ℝ)*wt t (i+1))] at g
  have v : trimmed X 0 0 = request X 0 := by simp [trimmed]
  rw [v] at g
  rw [e,sum_range_succ',sum_range_succ',stock]
  simp only [stock,show wt t 0 = 0 by simp [wt],mul_zero,add_zero]
  linarith only [g]

theorem paid_sum {X n : ℕ} {t : ℝ} (b : 1 < X) (l : 0 < Drift.scale X)
    (p : 0 ≤ t) (u : t ≤ 1) :
    (∑ i ∈ range n, (request X (i+1):ℝ)*wt t (i+2)) ≤
      (∑ i ∈ range n, Profile.target X (i+1)*wt t (i+2)) + n*t := by
  rw [show (n:ℝ)*t = ∑ _ ∈ range n, t by simp,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have z := Moving.positive b
  have h : 0 ≤ Profile.target X (i+1) := by unfold Profile.target;positivity
  have w := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h).le (bounds p (i+2)).1
  have s := small p u (i+1)
  rw [request]
  linarith only [s,w]

theorem first_round {X : ℕ} {y a : ℝ} (b : 1<X) (q : 0 ≤ y)
    (l : 0 < Drift.scale X) (p : 0 ≤ a) :
    (rounded X y:ℝ)*wt (a/Drift.scale X) 1 ≤
      y*a/2*resolution X+a/Drift.scale X := by
  have g := mul_le_mul_of_nonneg_right (rounding_up b q).le (by positivity : 0 ≤ a/Drift.scale X)
  rw [wt,pow_one,pow_one,resolution]
  have h : y*a/2*(forecast X/Drift.scale X) = y*forecast X*(a/Drift.scale X)/2 := by ring
  rw [h]
  linarith only [g,show 0 ≤ a/Drift.scale X by positivity]

#print axioms schedule
#print axioms paid_sum
#print axioms first_round
end
end GapTwo.Multi
