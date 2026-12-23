module
public import GroupHarmonic

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

theorem avg_vertex (t : Tet) :
    avg (vertex t) = scale t * (t.credit:ℝ)/(t.L:ℝ)/4 := by
  simp [avg,vertex,Tet.corners,Fin.sum_univ_succ,Tet.credit]
  ring

variable {g : Tag} {t : Tet}

theorem Fits.cash (ok : Fits g t) :
    (t.amount:ℝ)/10^14 ≤ |(columns t.chart).det| * (avg (vertex t)/6) := by
  have l : (0:ℝ) < t.L := by exact_mod_cast ok.L
  have r : (0:ℝ) < t.cap := by exact_mod_cast ok.cap
  have h : (t.amount:ℝ)*24*2000*(t.cap:ℝ)^4*(t.L:ℝ)^4 ≤
      10^14*(t.volume6:ℝ)*t.credit*256*prod t.weights*131 := by exact_mod_cast ok.value
  rw [avg_vertex,ok.determinant,scale]
  field_simp
  linarith only [h]

theorem Fits.lower (ok : Fits g t) :
    (t.amount:ℝ)/10^14 ≤ ∫ y in cell t.chart, price y := by
  exact ok.cash.trans (price_cell price ok.regular
    (integrable.mono_set (ok.inside.trans (in_room g))) (vertex t) fun _ hx => ok.pays hx)

#print axioms Fits.lower
end
end Calculator.GroupPrice
