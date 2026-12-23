import ShapeDensity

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

variable {a : ℝ}

def stepSize (a : ℝ) := a/1000000
def diameter (a : ℝ) := stepSize a + a/10^12
def cells := Quartic.depth
def fraction (a : ℝ) := total cells (stepSize a) / base 3 0 cells

theorem count : base 3 0 cells = 166668166671000004 := by
  rw [base,Nat.choose_eq_descFactorial_div_factorial]
  norm_num [cells,Quartic.depth,Nat.descFactorial,Nat.factorial]

theorem base_pos (j : ℕ) (h : j ≤ 6) : 0 < base 3 j cells :=
  Nat.cast_pos.mpr (Nat.choose_pos (by unfold cells Quartic.depth;omega))

theorem first_pos (p : 0 < a) : 0 < firstSum cells (stepSize a) := by
  have h : 0 < stepSize a := by unfold stepSize;positivity
  have h₁ := base_pos 1 (by decide)
  have h₂ := base_pos 2 (by decide)
  have h₃ := base_pos 3 (by decide)
  rw [firstSum,polynomial]
  linarith only [mul_pos h h₁,mul_pos (pow_pos h 2) h₂,mul_pos (pow_pos h 3) h₃]

theorem strict (p : 0 < a) : fraction a < 1 := by
  have u := first_pos p
  have t : 0 < stepSize a := div_pos p (by norm_num)
  have v := u.trans_le (signs cells t.le).2
  rw [fraction,div_lt_one (base_pos 0 (by decide)),total]
  exact sub_lt_self _ (by positivity)

theorem length_bound (p : 0 < a) (h : a ≤ 1) {i : ℕ} (u : i < cells) :
    0 < slope (stepSize a) i ∧ slope (stepSize a) i ≤ 3 := by
  have t : 0 < stepSize a := div_pos p (by norm_num)
  have w : (i:ℝ) < 1000002 := by exact_mod_cast u
  refine ⟨by unfold slope;positivity,?_⟩
  rw [slope,stepSize]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) i),w]

theorem minimum (p : 0 < a) (h : a ≤ 1) : 1/27 ≤ fraction a := by
  have t : 0 < stepSize a := div_pos p (by norm_num)
  have s : volumeSum cells (fun _ _ _ => 1/27) ≤
      volumeSum cells (fun i j k => 1/triple (slope (stepSize a)) i j k) := by
    refine vs_mono (fun i j k u => ?_)
    have r := length_bound p h (show i < cells by omega)
    have w := length_bound p h (show j < cells by omega)
    have z := length_bound p h (show k < cells by omega)
    apply one_div_le_one_div_of_le (mul_pos (mul_pos r.1 w.1) z.1)
    exact (mul_le_mul (mul_le_mul r.2 w.2 w.1.le (by norm_num)) z.2 z.1.le (by norm_num)).trans
      (by norm_num)
  rw [fraction,le_div_iff₀ (base_pos 0 (by decide)),←vs_one,←vs_mul]
  simpa only [mul_one] using s.trans (cost cells t.le)

#print axioms count
#print axioms base_pos
#print axioms first_pos
#print axioms strict
#print axioms length_bound
#print axioms minimum
end
end GapTwo.Shape
