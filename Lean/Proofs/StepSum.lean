module
public import StepCash

@[expose] public section


namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


theorem accumulate {h : ℝ → ℝ}
    (fint : IntervalIntegrable (density h) volume (29/100) (1/3))
    {i : ℚ} {rows : List (ℚ × ℚ)} (cov : covered i rows = true)
    (hc : accepts h rows i) :
    (total i rows : ℝ) ≤ ∫ t in edge i..1/3, density h t := by
  induction rows generalizing i with
  | nil =>
    simp only [covered,decide_eq_true_eq] at cov
    subst i
    norm_num [total,edge]
  | cons row rows ih =>
    obtain ⟨r,b⟩ := row
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at cov
    rw [accepts] at hc
    have u := one_cell fint cov.1 hc.1
    have v := ih cov.2 hc.2
    push_cast at v
    have a : (833:ℝ) ≤ i := by exact_mod_cast cov.1.1
    have b' : (i:ℝ) ≤ 959 := by exact_mod_cast cov.1.2.1
    have ha : 29/100 ≤ edge i := by unfold edge; linarith
    have he : edge i ≤ edge ((i:ℝ)-1) := by unfold edge; linarith
    have hf : edge ((i:ℝ)-1) ≤ 1/3 := by unfold edge; linarith
    rw [total,Rat.cast_add,← intervalIntegral.integral_add_adjacent_intervals
      (part fint ha he hf) (part fint (ha.trans he) hf le_rfl)]
    exact add_le_add u v

theorem saving {h : ℝ → ℝ}
    (fint : IntervalIntegrable (density h) volume (29/100) (1/3))
    (hp : ∀ x : ℝ, 0 ≤ h x) (hc : accepts h table 959) :
    0.0039684926 < ∫ t in (29:ℝ)/100..1/3, density h t := by
  have e := accumulate fint check hc
  have v := (Rat.cast_lt (K:=ℝ)).mpr value
  have ha : 29/100 ≤ edge ((959:ℚ):ℝ) := by norm_num [edge]
  have he : edge ((959:ℚ):ℝ) ≤ 1/3 := by norm_num [edge]
  have pos := intervalIntegral.integral_nonneg ha (f:=density h) (μ:=volume) (by
    intro t ht
    obtain ⟨a,b⟩ := ht
    unfold density
    exact div_nonneg (mul_nonneg (by norm_num) (hp _)) (mul_nonneg (by linarith) (by linarith [b.trans he])))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (part fint le_rfl ha he) (part fint ha he le_rfl)]
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_of_le pos e)
  push_cast at v
  linarith only [v]

#print axioms saving
