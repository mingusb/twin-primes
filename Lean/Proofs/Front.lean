module
public import SieveTime

@[expose] public section

namespace Calculator.DoubleSieve
open SieveWindow Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def front (a b x y : ℝ) := ∫ t in x..y,
  (0.0175 * log (0.283199 / (a-b*t-0.12313))) / (t*(a-b*t))

theorem lead_one {a b x y k m : ℝ} (px : 0 < x) (xy : x ≤ y)
    (pm : 0 < m)
    (good : ∀ t ∈ Icc x y, 0 < a-b*t-0.12313 ∧ a-b*t-0.12313 ≤ 0.283199 ∧
      t*(a-b*t) ≤ m)
    (val : k ≤ 0.0175 * log (0.283199 / (a-b*((x+y)/2)-0.12313)) / m) :
    (y-x)*k ≤ front a b x y := by
  let c := (x+y)/2
  have pc := (good c (by unfold c; exact ⟨by linarith,by linarith⟩)).1
  let e := a-b*c-0.12313
  have pe : 0 < e := pc
  let d := 0.0175*b/(m*e)
  rw [← line x y k d]
  unfold front
  apply intervalIntegral.integral_mono_on xy (Continuous.intervalIntegrable (by fun_prop) _ _)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le xy]
    intro t ht
    have pt := px.trans_le ht.1
    have pos := (good t ht).1
    have p : 0 < a-b*t := by linarith
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  intro t ht
  have pt := px.trans_le ht.1
  obtain ⟨p,q,z⟩ := good t ht
  have r : 0 < a-b*t := by linarith
  have pos := log_nonneg ((one_le_div p).mpr q)
  refine le_trans ?_ (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) pos)
    (mul_pos pt r) z)
  change k + d*(t-c) ≤ _
  refine le_trans (add_le_add_left val _ ) ?_
  change 0.0175 * log (0.283199 / e) / m + _ ≤ _
  rw [log_div (by norm_num) p.ne',log_div (by norm_num) pe.ne']
  have l := log_line p pe
  have h : a-b*t-0.12313-e = -b*(t-c) := by unfold e; ring
  rw [h] at l
  unfold d
  field_simp
  field_simp at l
  linarith

theorem ratio_floor {x k m : ℚ} (_px : 0 < x) (pm : 0 < m)
    (u : 1 ≤ (283199/1000000)/x)
    (v : k*m ≤ 175/10000*l ((283199/1000000)/x)) :
    (k:ℝ) ≤ 0.0175 * log (0.283199 / (x:ℝ)) / m := by
  have a := (Rat.cast_le (K:=ℝ)).mpr v
  have b := (bounds _ u).1
  push_cast at a b
  rw [le_div_iff₀ (by exact_mod_cast pm)]
  norm_num at a b ⊢
  linarith
end
end Calculator.DoubleSieve
