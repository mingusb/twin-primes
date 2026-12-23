import ClumpCell

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

def coeff (v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, n => tally (fun i => tick (v+i) * coeff v j (n-i)) n

theorem to_sum (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,sum_range_succ,ih]

theorem major (v j n : ℕ) :
    (coeff v (j+1) n:ℝ) = ∑ i ∈ range n, (tick (v+i):ℝ) * (coeff v j (n-i):ℝ) := by
  rw [coeff,to_sum,Nat.cast_sum]
  simp only [Nat.cast_mul]

def capacity (v j n : ℕ) := (coeff v j n:ℝ) / ((j.factorial:ℝ)* (radix:ℝ)^j)

theorem bound {v : ℕ} (h : 0 < v) (N : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ j, ∀ n ≤ N, mass X v j n ≤ capacity v j n := by
  filter_upwards [all_bins h N] with X g j
  induction j with
  | zero => intro n _;simpa only [capacity,coeff,Nat.factorial_zero,Nat.cast_one,pow_zero,
      one_mul,div_one] using constant X v n
  | succ j ih =>
    intro n a
    have t : 0 < (radix:ℝ) := by norm_num [radix]
    have u : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [←mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<j+1)]
    refine (recurse X v j n).trans ?_
    rw [capacity,major,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      pow_succ,Finset.sum_div,Finset.mul_sum]
    apply sum_le_sum
    intro i w
    refine (mul_le_mul (g _ ((mem_range.mp w).trans_le a)) (ih _ (by omega))
      (mass_pos _ _ _ _) (by positivity)).trans_eq ?_
    rw [capacity]
    field_simp

#print axioms to_sum
#print axioms major
#print axioms bound
end
end GapTwo.Clump
