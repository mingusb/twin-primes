import ShapeFunctional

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

variable {n : ℕ} {t b x : ℝ}

def firstSum (n : ℕ) (t : ℝ) := polynomial n t 0 - base 3 0 n
def secondSum (n : ℕ) (t : ℝ) := polynomial n (2*t+t^2) (2*t^2) - polynomial n t 0
def price (n : ℕ) (t : ℝ) := firstSum n t / secondSum n t
def total (n : ℕ) (t : ℝ) := base 3 0 n - firstSum n t ^ 2 / secondSum n t

theorem triple_size (h : 0 ≤ t) (i j k : ℕ) : 1 ≤ triple (slope t) i j k := by
  have u (q : ℕ) : 1 ≤ slope t q := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (u i) (u j)) (u k)

theorem moments (n : ℕ) (t : ℝ) :
    volumeSum n (fun i j k => triple (slope t) i j k - 1) = firstSum n t ∧
    volumeSum n (fun i j k => (triple (slope t) i j k)^2 - triple (slope t) i j k) =
      secondSum n t := by
  constructor
  · rw [vs_sub n (triple (slope t)) (fun _ _ _ => 1),vs_linear,vs_one,firstSum]
  · rw [vs_sub n (fun i j k => (triple (slope t) i j k)^2) (triple (slope t)),
      vs_quadratic,vs_linear,secondSum]

theorem signs (n : ℕ) (h : 0 ≤ t) :
    0 ≤ firstSum n t ∧ firstSum n t ≤ secondSum n t := by
  obtain ⟨u,v⟩ := moments n t
  rw [←u,←v]
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
      sub_nonneg.mpr (triple_size h i j k)
  apply vs_mono
  intro i j k _
  nlinarith only [sq_nonneg (triple (slope t) i j k - 1)]

theorem saves (n : ℕ) (h : 0 ≤ t) : total n t ≤ base 3 0 n := by
  have v := le_trans (signs n h).1 (signs n h).2
  exact sub_le_self _ (div_nonneg (sq_nonneg _) v)

theorem majorant (u : 1 ≤ x) (b : ℝ) :
    1/x ≤ 1 - 2*b*(x-1) + b^2*(x^2-x) := by
  rw [div_le_iff₀ (zero_lt_one.trans_le u)]
  linarith only [mul_nonneg (sub_nonneg.mpr u) (sq_nonneg (1-b*x))]

theorem cost (n : ℕ) (h : 0 ≤ t) :
    volumeSum n (fun i j k => 1/triple (slope t) i j k) ≤ total n t := by
  let b := price n t
  let g := triple (slope t)
  have r : volumeSum n (fun i j k => 1/g i j k) ≤
      volumeSum n (fun i j k => 1 - 2*b*(g i j k-1) + b^2*((g i j k)^2-g i j k)) :=
    vs_mono fun i j k _ => majorant (triple_size h i j k) b
  rw [vs_add n (fun i j k => 1-2*b*(g i j k-1)) (fun i j k => b^2*((g i j k)^2-g i j k)),
    vs_sub n (fun _ _ _ => 1) (fun i j k => 2*b*(g i j k-1)),vs_one,
    vs_mul n (2*b) (fun i j k => g i j k - 1),vs_mul n (b^2) (fun i j k => (g i j k)^2-g i j k)] at r
  unfold g at r
  rw [(moments n t).1,(moments n t).2] at r
  apply r.trans_eq
  unfold total b price
  by_cases e : secondSum n t = 0
  · simp [e]
  field_simp
  ring

#print axioms triple_size
#print axioms moments
#print axioms signs
#print axioms saves
#print axioms majorant
#print axioms cost
end
end GapTwo.Shape
