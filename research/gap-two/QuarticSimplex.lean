import QuarticFloor

namespace GapTwo.Quartic
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
noncomputable section

def region (j : ℕ) (n : ℝ) : ℝ :=
  if j = 0 then 1 else if j = 1 then n else if j = 2 then n*(n+1)/4 else n*(n+1)*(n+2)/36

theorem slice_area {j : ℕ} (b : j ≤ 2) (n : ℕ) :
    (∑ i ∈ range n, region j ((n-i:ℕ):ℝ)) = (j+1:ℝ) * region (j+1) n := by
  induction n with
  | zero => interval_cases j <;> norm_num [region]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,Nat.sub_zero,ih,Nat.cast_add,Nat.cast_one]
    interval_cases j <;> norm_num [region] <;> ring

theorem simplex_at (X v N : ℕ) {w : ℝ} (p : 0 ≤ w)
    (b : ∀ i < N, Clump.unit X v i ≤ w) :
    Clump.mass X v 3 N ≤ (N:ℝ)*(N+1)*(N+2)/36*w^3 := by
  have s (j : ℕ) (h : j ≤ 3) (n : ℕ) (a : n ≤ N) :
      Clump.mass X v j n ≤ region j n * w^j := by
    induction j generalizing n with
    | zero => simpa [region] using Clump.constant X v n
    | succ j ih =>
      rw [←mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < j+1)]
      refine (Clump.recurse X v j n).trans ?_
      calc
        _ ≤ ∑ i ∈ range n, w * (region j (↑(n-i:ℕ):ℝ) * w^j) := by
          exact sum_le_sum fun i r => mul_le_mul (b i ((mem_range.mp r).trans_le a))
            (ih (by omega) _ (by omega)) (Clump.mass_pos _ _ _ _) (by positivity)
        _ = _ := by
          rw [←Finset.mul_sum,←Finset.sum_mul,slice_area (by omega),pow_succ]
          ring
  apply (s 3 le_rfl N le_rfl).trans_eq
  norm_num [region]

#print axioms slice_area
#print axioms simplex_at
end
end GapTwo.Quartic
