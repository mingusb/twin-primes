import PrimeIdentity

namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600


/-- Change the coefficient in the integral without changing any of
the error estimates in the explicit formula. -/
theorem rescale {b L : ℝ} {G : ℝ → ℝ} (hb : minB ≤ b)
    (hl : h ≤ L) (est : ∀ t, 0 ≤ t → G t ≤ halfCap b t)
    (ok : IntervalIntegrable (polar b G) volume 0 L) :
    (∫ t in (0:ℝ)..L, polar b G t) < (minB/b)*0.2294533693877 := by
  have a : 0 < minB := by norm_num [minB,C,delta]
  have d := a.trans_le hb
  let J (t : ℝ) := minB/b * G t
  have cap' (t : ℝ) (z : 0 ≤ t) : J t ≤ halfCap minB t := by
    refine (mul_le_mul_of_nonneg_left (est t z) (div_pos a d).le).trans_eq ?_
    unfold halfCap
    field_simp
  have eq : polar minB J = fun t => b/minB * polar b G t := by
    funext t
    unfold polar J
    field_simp
  have r : IntervalIntegrable (polar minB J) volume 0 L := by
    rw [eq]
    exact ok.const_mul _
  have p := principal_integral le_rfl hl cap' r
  rw [eq,intervalIntegral.integral_const_mul] at p
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left p (div_pos a d))
  field_simp

theorem tightened {b T : ℝ} (hb : minB ≤ b)
    (discount : delta/b ≤ 1.320323669553) (w : Spectral b T) :
    T ≤ 0.234437090640462104 := by
  have a := zero_bound w.entries w.first w.second w.sum w.boundA w.boundB
  have r : minB/b ≤ 1.320323669553/1.320324 := by
    unfold minB C
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right discount (by norm_num)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L,l,c,v⟩ := w.formula ε hε
  linarith only [v,a,rescale hb l w.half c,r]

#print axioms rescale
#print axioms tightened

end
end PrimeWindows.Brun.Pole.Gu
