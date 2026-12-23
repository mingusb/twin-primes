module
public import ConductorLocal

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

/-- We keep the version 2 scale and split the exponential in two.
Only the summable half needs to be added over the divisors. -/
def z (v : ℝ) := 6/25 * exp (v/4)
theorem zp (v : ℝ) : 0 < z v := by unfold z; positivity
def r0 (v : ℝ) := exp (-1/(2*z v))
theorem r0p (v : ℝ) : 0 < r0 v := exp_pos _
theorem r0s (v : ℝ) : r0 v < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by have := zp v; positivity))

theorem geom (v : ℝ) : (1-r0 v)⁻¹ ≤ 1+2*z v := by
  have hz := zp v
  have pr : 0 < 1-r0 v := sub_pos.mpr (r0s _)
  rw [inv_le_iff_one_le_mul₀ pr]
  have hz2 : 0 < 2*z v := by positivity
  have a := Real.add_one_le_exp (1/(2*z v))
  have b : (1+2*z v) * r0 v ≤ 2*z v := by
    rw [r0,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    calc
      _ = 2*z v*(1/(2*z v)+1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a hz2.le
  linarith

theorem threshold {v : ℝ} (hv : V ≤ v) :
    v + 40 ≤ exp (3*v/4) := by
  have w : 43 ≤ v := le_trans (by norm_num [V]) hv
  have f : 2 ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have g : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith
  have s := add_one_le_exp (3*v/4-2)
  calc
    _ ≤ 4 * (3*v/4-2+1) := by linarith
    _ ≤ exp 2 * exp (3*v/4-2) :=
      mul_le_mul g s (by linarith) (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; ring

theorem rare {d : ℕ} {v : ℝ} (hv : V ≤ v) (hd : exp v ≤ (d:ℝ)+2) :
    v+40 ≤ d/(2*z v) := by
  have w : 43 ≤ v := le_trans (by norm_num [V]) hv
  have dv := add_one_le_exp v
  have zz : 0 < 2*z v := by have := zp v; positivity
  apply (threshold hv).trans
  rw [le_div_iff₀ zz, z]
  calc
    _ = 12/25 * exp (3*v/4+v/4) := by rw [exp_add]; ring
    _ ≤ _ := by rw [show 3*v/4+v/4=v by ring]; linarith

theorem total_tail {b v : ℝ} (hb : minB ≤ b) (hv : V ≤ v) :
    2*exp (-(v+40))*(1-r0 v)⁻¹ ≤ leak*b*exp (-(v-V)/8) := by
  have w : 43 ≤ v := le_trans (by norm_num [V]) hv
  have zz : 1 ≤ exp (v/4) := Real.one_le_exp_iff.mpr (by linarith)
  have eq : 1 + 2*z v ≤ 2 * exp (v/4) := by unfold z; linarith
  have c : 4*exp (-40) ≤ leak*b := by
    have hu : (2:ℝ)^40 ≤ exp 40 := by
      rw [show (40:ℝ) = (40:ℕ)* (1:ℝ) by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
    rw [exp_neg]
    refine le_trans (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by norm_num) hu) (by norm_num : (0:ℝ) ≤ 4) |>.trans' (by simp)) ?_
    norm_num [minB,C,delta,leak] at hb ⊢
    linarith
  calc
    _ ≤ 2*exp (-(v+40)) * (2*exp (v/4)) :=
      mul_le_mul_of_nonneg_left ((geom v).trans eq) (by positivity)
    _ = 4*exp (-40)*exp (-(3*v)/4) := by
      rw [mul_assoc 4,← exp_add, show -40+ -(3*v)/4 = -(v+40) + v/4 by ring,
        exp_add]
      ring
    _ ≤ _ := mul_le_mul c (Real.exp_le_exp.mpr (by unfold V; linarith))
      (exp_pos _).le ((by positivity : 0 ≤ 4*exp (-40)).trans c)

#print axioms rare
#print axioms total_tail
end
end PrimeWindows.Brun.Pole.Gu
