module
public import QuarticSimplex

@[expose] public section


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

variable {a : ℝ}
def depth : ℕ := 1000002
def mesh (a : ℝ) := ⌈1000000 / a⌉₊

def endpoint (a : ℝ) := Clump.endpt (mesh a) 3 Quartic.depth

theorem room (p : 0 < a) (h : a ≤ 1) :
    0 < endpoint a ∧ endpoint a ≤ 1 ∧ (3+a)+a/1000001 ≤ 8*endpoint a := by
  have np : 0 < (mesh a:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity : (0:ℝ)<1000000/a))
  have v : (1000000:ℝ) ≤ mesh a :=
    ((le_div_iff₀ p).mpr (by linarith) : (1000000:ℝ) ≤ 1000000/a).trans (Nat.le_ceil _)
  have r : (mesh a:ℝ) * a ≤ 1000001 := by
    unfold mesh
    linarith only [h,mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (by positivity : (0:ℝ) ≤ 1000000/a)) p,div_mul_cancel₀ 1000000 p.ne']
  unfold endpoint Clump.endpt Quartic.depth
  push_cast
  refine ⟨by positivity,?_,?_⟩
  · rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [v]
  field_simp
  linarith only [r]


end
end GapTwo.Quartic
