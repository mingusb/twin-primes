import SlideVolume

namespace GapTwo.Shape
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

/-- The jth binomial moment of a strict sum of h interval indices. -/
def base (h j n : ℕ) : ℝ := (Nat.choose (n+h-1) (h+j) : ℝ)
def kernel (d i : ℕ) : ℝ := (Nat.choose i d : ℝ)

theorem one (n : ℕ) : base 0 0 n = 1 := by simp [base]
theorem start (h j : ℕ) : base (h+1) j 0 = 0 := by
  rw [base,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem step (n h j : ℕ) :
    base (h+1) j (n+1) = base h j (n+1) + base (h+1) j n := by
  simp only [base,show n+1+(h+1)-1=n+h+1 by omega,show n+1+h-1=n+h by omega,
    show n+(h+1)-1=n+h by omega,show h+1+j=(h+j)+1 by omega,
    Nat.choose_succ_succ,Nat.cast_add]

theorem side (n h j : ℕ) :
    base (h+1) (j+1) (n+1) = base (h+1) j n + base (h+1) (j+1) n := by
  simp only [base,show n+1+(h+1)-1=n+h+1 by omega,show n+(h+1)-1=n+h by omega,
    show h+1+(j+1)=(h+1+j)+1 by omega,Nat.choose_succ_succ,Nat.cast_add]

theorem reduce (n h j k : ℕ) :
    ∑ i ∈ range n, kernel k i * base h j (n-i) = base (h+1) (j+k) n := by
  induction n generalizing k with
  | zero => simp only [range_zero,sum_empty,start]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,Nat.sub_zero]
    cases k with
    | zero =>
      simp only [show ∀ i, kernel 0 (i+1) = kernel 0 i by simp [kernel],ih,Nat.add_zero,
        show kernel 0 0 = 1 by simp [kernel],one_mul,step n h j]
      exact add_comm _ _
    | succ k =>
      have r (i : ℕ) : kernel (k+1) (i+1) = kernel k i + kernel (k+1) i := by
        simp only [kernel,Nat.choose_succ_succ,Nat.cast_add]
      simp only [r,show kernel (k+1) 0 = 0 by simp [kernel],zero_mul,add_zero,add_mul,
        sum_add_distrib,ih,←Nat.add_assoc,side]

#print axioms one
#print axioms start
#print axioms step
#print axioms side
#print axioms reduce
end
end GapTwo.Shape
