import ShapePascal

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

def atom (x y : ℝ) (i : ℕ) := kernel 0 i + x * kernel 1 i + y * kernel 2 i
def next (f g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i * g (n-i)

theorem next_add (f g h : ℕ → ℝ) :
    next f (fun n => g n + h n) = fun n => next f g n + next f h n := by
  ext n
  simp only [next,mul_add,sum_add_distrib]

theorem next_mul (x : ℝ) (f g : ℕ → ℝ) :
    next f (fun n => x * g n) = fun n => x * next f g n := by
  ext n
  rw [next,next,Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem next_base (x y : ℝ) (h j : ℕ) :
    next (atom x y) (base h j) = fun n => base (h+1) j n +
      x * base (h+1) (j+1) n + y * base (h+1) (j+2) n := by
  ext n
  simp only [next,atom,add_mul,mul_assoc,sum_add_distrib,←Finset.mul_sum,reduce,Nat.add_zero]

def cube (f : ℕ → ℝ) (n : ℕ) := next f (next f (next f (base 0 0))) n

/-- Coefficients of the cube of 1 + x t + y t². -/
def polynomial (n : ℕ) (x y : ℝ) :=
  base 3 0 n + 3*x*base 3 1 n + (3*x^2+3*y)*base 3 2 n +
  (x^3+6*x*y)*base 3 3 n + (3*x^2*y+3*y^2)*base 3 4 n +
  3*x*y^2*base 3 5 n + y^3*base 3 6 n

theorem collapse (n : ℕ) (x y : ℝ) : cube (atom x y) n = polynomial n x y := by
  simp only [cube,next_base,next_add,next_mul,polynomial]
  ring

theorem binomial (i : ℕ) : 2*kernel 2 i + (i:ℝ) = (i:ℝ)^2 := by
  have y := Nat.choose_succ_right_eq i 1
  rw [Nat.choose_one_right] at y
  have h : 2*(Nat.choose i 2) + i = i^2 := by
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.add_sub_cancel] at y
      rw [mul_comm 2,←show (i+1)*i=(i+1).choose 2 * 2 by exact y.symm]
      ring
  unfold kernel
  exact_mod_cast h

def slope (t : ℝ) (i : ℕ) := 1+t*i

theorem first (t : ℝ) : slope t = atom t 0 := by
  ext i
  simp [slope,atom,kernel]

theorem second (t : ℝ) :
    (fun i => (slope t i)^2) = atom (2*t+t^2) (2*t^2) := by
  ext i
  simp only [slope,atom,show kernel 0 i = 1 by simp [kernel],
    show kernel 1 i = i by simp [kernel]]
  linarith only [congrArg (fun b => t^2*b) (binomial i)]

#print axioms next_add
#print axioms next_mul
#print axioms next_base
#print axioms collapse
#print axioms binomial
#print axioms first
#print axioms second
end
end GapTwo.Shape
