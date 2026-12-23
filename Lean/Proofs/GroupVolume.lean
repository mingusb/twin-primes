module
public import GroupWalls

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

variable {t : Tet} {g : Tag}

theorem Fits.determinant (ok : Fits g t) :
    |(columns t.chart).det| = (t.volume6:ℝ)/(t.L:ℝ)^3 := by
  have l : 0 < (t.L:ℝ) := by exact_mod_cast ok.L
  unfold Tet.volume6
  rw [Int.cast_abs,← abs_of_pos (pow_pos l 3),← abs_div]
  congr 1
  simp [Matrix.det_fin_three,columns,Tet.chart,Tet.corners,pt,det,add,neg,mul]
  ring

theorem Fits.regular (ok : Fits g t) : (columns t.chart).det ≠ 0 := by
  apply abs_pos.mp
  rw [ok.determinant]
  exact div_pos (by exact_mod_cast ok.vol) (pow_pos (by exact_mod_cast ok.L) _)

theorem Fits.inside (ok : Fits g t) : cell t.chart ⊆ g.chamber :=
  fun _ hx p hp => side_cell ok (ok.walls p hp) hx

theorem price_cell {T : Fin 4 → V 3} (f : V 3 → ℝ)
    (h : (columns T).det ≠ 0) (hi : IntegrableOn f (cell T) volume)
    (z : V 4) (hf : ∀ x ∈ base 3 1, mix z x ≤ f (vector T x)) :
    |(columns T).det| * (avg z/6) ≤ ∫ x in cell T, f x := by
  rw [transport h]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show (6:ℝ) = (Nat.factorial 3:ℝ) by norm_num [Nat.factorial], ← integrate_mix z]
  have u := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (open_base 3 1).measurableSet (der T) (inj T h).injOn f).mp hi
  have v := u.const_mul |(columns T).det|⁻¹
  refine setIntegral_mono_on ?_ ?_ (open_base 3 1).measurableSet hf
  · rw [funext (mix_eq z)]
    exact linear_ok _ _ _
  · simpa only [IntegrableOn,determinant,smul_eq_mul,inv_mul_cancel_left₀ (abs_ne_zero.mpr h)] using v

#print axioms price_cell

end
end Calculator.GroupPrice
