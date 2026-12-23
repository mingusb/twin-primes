import ShapeRatio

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

variable {a C : ℝ} {U i : ℕ}

theorem each (p : 0 < a) (h : a ≤ 1) (u : i < cells)
    (b : Clump.unit U (mesh a) i ≤ 1/((mesh a:ℝ)+i) + C/log (Y U))
    (c : 3*10^12*C ≤ a*log (Y U)) :
    Clump.unit U (mesh a) i ≤ diameter a / slope (stepSize a) i := by
  obtain ⟨r,f⟩ := length_bound p h u
  have t : 0 < mesh a := Nat.ceil_pos.mpr (by positivity)
  have z : 1/((mesh a:ℝ)+i) ≤ stepSize a / slope (stepSize a) i := by
    rw [div_le_div_iff₀ (by positivity) r,slope,stepSize]
    have v : 1000000 ≤ (mesh a:ℝ)*a := (div_le_iff₀ p).mp (Nat.le_ceil _)
    linarith only [v]
  have e : C/log (Y U) ≤ (a/10^12)/slope (stepSize a) i := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) r f)
    rw [div_le_div_iff₀ (yl U) (by norm_num)]
    linarith only [c]
  rw [diameter,add_div]
  exact b.trans (add_le_add z e)

theorem compact (p : 0 < a) (h : a ≤ 1)
    (b : ∀ i < cells, Clump.unit U (mesh a) i ≤ diameter a / slope (stepSize a) i) :
    Clump.mass U (mesh a) 3 cells ≤ 0.02777812*a^3*fraction a := by
  have r := weighted (by unfold stepSize;positivity : 0 ≤ stepSize a)
    (by unfold diameter stepSize;positivity : 0 ≤ diameter a) b
  have g := (show (0:ℝ) < 1/27 by norm_num).trans_le (minimum p h)
  have m : total cells (stepSize a) = fraction a * base 3 0 cells :=
    (div_mul_cancel₀ _ (base_pos 0 (by decide)).ne').symm
  apply r.trans
  rw [m,count,diameter,stepSize]
  linarith only [mul_pos (pow_pos p 3) g]

theorem volume {a : ℕ → ℝ} (m : Slide.Motion a) :
    ∀ᶠ X : ℕ in atTop, ∑ n ∈ regionRows (a X) X, 1/(n:ℝ) ≤
      0.02777812*(a X)^3*fraction (a X) := by
  obtain ⟨D,_,g⟩ := Slide.window_uniform
  filter_upwards [m.small,(Slide.wide_one m).eventually (eventually_ge_atTop (max (3*10^12*D) 6000000)),
    eventually_gt_atTop 1] with X t b u
  have y := Real.log_le_log (Nat.cast_pos.mpr (show 0 < X by omega))
    (Nat.cast_le.mpr (show X ≤ Y X by unfold Y;omega))
  have k := b.trans (mul_le_mul_of_nonneg_left y t.1.le)
  obtain ⟨U,l,i,j⟩ := Slide.fit t.1 t.2 (le_trans (le_max_right _ _) k)
  have z := k.trans (mul_le_mul_of_nonneg_left l t.1.le)
  have d : 16 ≤ log (Y U) := by
    linarith only [le_trans (le_max_right _ _) z,mul_le_of_le_one_left (yl U).le t.2]
  have f : 0 < mesh (a X) := Nat.ceil_pos.mpr (div_pos (by norm_num) t.1)
  exact (volume_le t.1 t.2 i j).trans (compact t.1 t.2
    (fun s w => each t.1 t.2 w (g U d _ f s) (le_trans (le_max_left _ _) z)))

#print axioms each
#print axioms compact
#print axioms volume
end
end GapTwo.Shape
