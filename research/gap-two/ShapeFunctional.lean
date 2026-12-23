import ShapeMoment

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

def volumeSum (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range (n-i), ∑ k ∈ range (n-i-j), f i j k

def triple (f : ℕ → ℝ) (i j k : ℕ) := f i * f j * f k

theorem tri (n : ℕ) (f : ℕ → ℝ) : volumeSum n (triple f) = cube f n := by
  simp only [cube,next,volumeSum,triple,one,mul_one,Finset.mul_sum,mul_assoc]

theorem vs_sub (n : ℕ) (f g : ℕ → ℕ → ℕ → ℝ) :
    volumeSum n (fun i j k => f i j k - g i j k) = volumeSum n f - volumeSum n g := by
  simp only [volumeSum,sum_sub_distrib]

theorem vs_add (n : ℕ) (f g : ℕ → ℕ → ℕ → ℝ) :
    volumeSum n (fun i j k => f i j k + g i j k) = volumeSum n f + volumeSum n g := by
  simp only [volumeSum,sum_add_distrib]

theorem vs_mul (n : ℕ) (x : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    volumeSum n (fun i j k => x*f i j k) = x*volumeSum n f := by
  simp only [volumeSum,Finset.mul_sum]

theorem vs_mono {n : ℕ} {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i j k, i+j+k < n → f i j k ≤ g i j k) : volumeSum n f ≤ volumeSum n g := by
  refine sum_le_sum fun i x => sum_le_sum fun j y => sum_le_sum fun k z => ?_
  rw [mem_range] at x y z
  exact h i j k (by omega)

theorem vs_one (n : ℕ) :
    volumeSum n (fun _ _ _ => 1) = base 3 0 n := by
  have u := tri n (slope 0)
  rw [first,collapse] at u
  simpa [volumeSum,triple,atom,kernel,polynomial] using u

theorem vs_linear (n : ℕ) (t : ℝ) :
    volumeSum n (triple (slope t)) = polynomial n t 0 := by
  rw [tri,first,collapse]

theorem vs_quadratic (n : ℕ) (t : ℝ) :
    volumeSum n (fun i j k => (triple (slope t) i j k)^2) =
      polynomial n (2*t+t^2) (2*t^2) := by
  have u := tri n (fun i => (slope t i)^2)
  rw [second,collapse] at u
  rw [←u,←second]
  simp only [volumeSum,triple,mul_pow]

#print axioms tri
#print axioms vs_sub
#print axioms vs_add
#print axioms vs_mul
#print axioms vs_mono
#print axioms vs_one
#print axioms vs_linear
#print axioms vs_quadratic
end
end GapTwo.Shape
