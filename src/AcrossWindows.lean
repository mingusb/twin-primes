import WideRange
import Shared4096

/-! Carry one early ceiling across any number of adjacent intervals.
No artificial subtraction at internal endpoints. In particular, a test
that cannot succeed by doubling once can have room after four doublings. -/
namespace PrimeWindows.Benchmark
open Finset Filter ShiftTest
noncomputable section

def shift (y i : ℕ) := 2^i*y

theorem telescope (y n : ℕ) :
    primeCount (shift y n) = primeCount y + ∑ i ∈ range n, (T (shift y i):ℝ) := by
  induction n with
  | zero => simp [shift]
  | succ k ih =>
    have next : shift y (k+1) = 2*shift y k := by unfold shift; ring
    rw [next,window,ih,sum_range_succ,add_assoc]

def bridge {y n : ℕ} (p : Bounds (primeCount y)) (q : Bounds (primeCount (shift y n))) :
    Bounds (∑ i ∈ range n, (T (shift y i):ℝ)) :=
  (q.difference p (telescope y n)).nonnegative (by positivity)

theorem locate {n y : ℕ} {u : ℝ} (pos : 0 < u)
    (count : u ≤ ∑ i ∈ range n, (T (shift y i):ℝ)) :
    ∃ i < n, 0 < T (shift y i) := by
  by_contra! none
  have z : (∑ i ∈ range n, (T (shift y i):ℝ)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    exact_mod_cast none i (mem_range.mp hi)
  exact pos.not_ge (count.trans z)

theorem wide_test {a c ε : ℝ} {x y n j : ℕ} (size : shift y n = x)
    (earlier : primeCount y ≤ (a+ε)*forecast y)
    (later : c*forecast x ≤ restricted x)
    (hj : 0 < j) (cap : x+2 ≤ (2^j)^21) :
    allowance a c ε x y - (eliminated x [2,3]:ℝ) - 26*(2^j:ℝ)^13/(4*j) ≤
      ∑ i ∈ range n, (T (shift y i):ℝ) := by
  have h := combine hj cap (bs:=[2,3]) (by simp) (by simp) le_rfl later
  have k := telescope y n
  rw [size] at k
  unfold allowance
  linarith only [earlier,h,k]

theorem four_bands {a c ε cost : ℝ} {y j : ℕ}
    (earlier : primeCount y ≤ (a+ε)*forecast y)
    (later : c*forecast (16*y) ≤ restricted (16*y))
    (hj : 0 < j) (cap : 16*y+2 ≤ (2^j)^21)
    (margin : cost < allowance a c ε (16*y) y)
    (hit : (eliminated (16*y) [2,3]:ℝ) + 26*(2^j:ℝ)^13/(4*j) ≤ cost) :
    ∃ i < 4, 0 < T (shift y i) := by
  have s : shift y 4 = 16*y := by norm_num [shift]
  exact locate (by linarith only [margin,hit]) (wide_test s earlier later hj cap)

def FourBudget (v : ℝ) : Prop :=
  ∀ k : ℕ, ∃ y j : ℕ, k < y ∧ 0 < j ∧ 16*y+2 ≤ (2^j)^21 ∧
    (eliminated (16*y) [2,3]:ℝ) + 26*(2^j:ℝ)^13/(4*j) ≤ v*forecast y

theorem across {a c v : ℝ} (p : CountLimit a) (s : SmallPool c)
    (margin : ∀ y : ℕ, 2^64 ≤ y → v*forecast y < allowance a c 0.00001 (16*y) y)
    (hit : FourBudget v) : PaperLib.Nat.TwinPrimeConjecture := by
  apply solve p s (by norm_num : (0:ℝ) < 0.00001)
  intro k
  obtain ⟨y,j,hy,hj,cap,cost⟩ := hit (k+2^64)
  have m := margin y (by omega)
  refine ⟨16*y,y,j,by omega,by omega,hj,cap,?_⟩
  unfold allowance at m
  linarith only [m,cost]

theorem cited_four (p : CountLimit 3.18703) (l : PairBand.ChenIbarra)
    (w : PairBand.WeiStrip) (hit : FourBudget 1.7088) :
    PaperLib.Nat.TwinPrimeConjecture :=
  across p (PairBand.withWei l w) (fun _ y => (wide_allowance y).1) hit

theorem proposed_four (h : Transfers) (hit : FourBudget 1.7584) :
    PaperLib.Nat.TwinPrimeConjecture :=
  across (proposed h).ceiling (proposed h).part (fun _ y => (wide_allowance y).2) hit

#print axioms telescope
#print axioms four_bands
#print axioms cited_four
#print axioms proposed_four
end
end PrimeWindows.Benchmark
