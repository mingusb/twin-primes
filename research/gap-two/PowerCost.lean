import PowerFailure
import SharpSeries

namespace GapTwo.Graded
open Strip Filter Real
open scoped Topology
noncomputable section

def bill (r : ℕ → ℝ) (X : ℕ) :=
  Soft.normal X (((Soft.twins X).card:ℝ) - Soft.score (r X) X)

theorem curve : ContinuousAt Sharp.costCurve 0 := by
  unfold Sharp.costCurve
  fun_prop (disch:=norm_num)

theorem negligible {r : ℕ → ℝ} (a : ∀ᶠ X : ℕ in atTop, 0 ≤ r X)
    (t : Tendsto (fun X => r X * Drift.scale X) atTop (𝓝 0)) :
    Tendsto (bill r) atTop (𝓝 0) := by
  have g := curve.tendsto.comp t
  rw [show Sharp.costCurve 0 = 0 by norm_num [Sharp.costCurve]] at g
  apply squeeze_zero' _ _ g
  · filter_upwards [a] with X h
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Soft.sound h X)) (sq_nonneg _))
      (Nat.cast_nonneg _)
  filter_upwards [a,Sharp.all_scores,t.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 1] with X b s u x
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have q := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s _ b u) (sq_nonneg (log X))) p.le
  refine q.trans_eq ?_
  rw [Sharp.size,Function.comp_apply]
  field_simp

theorem fast {s : ℝ} (b : 1 < s) :
    Tendsto (bill (ratio s)) atTop (𝓝 0) := by
  have t := Drift.scale_limit.eventually (eventually_gt_atTop 0)
  apply negligible
  · filter_upwards [t] with X p
    unfold ratio
    positivity
  have v : Tendsto (fun X => (Drift.scale X)^(s-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr b)).comp Drift.scale_limit
  apply v.inv_tendsto_atTop.congr'
  filter_upwards [t] with X p
  rw [Pi.inv_apply,Real.rpow_sub p,Real.rpow_one,inv_div,ratio,inv_mul_eq_div]

def positive_mass (f : ℕ → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X ≥ N, c ≤ Soft.normal X (f X)

theorem density_test {r : ℕ → ℝ} (a : ∀ᶠ X : ℕ in atTop, 0 ≤ r X)
    (h : Tendsto (bill r) atTop (𝓝 0)) :
    positive_mass (fun X => Soft.score (r X) X) ↔
      positive_mass (fun X => (Soft.twins X).card) := by
  constructor
  · rintro ⟨c,p,u⟩
    obtain ⟨n,t⟩ := eventually_atTop.mp a
    refine ⟨c,p,fun N => ?_⟩
    obtain ⟨X,v,b⟩ := u (max n N)
    exact ⟨X,(le_max_right _ _).trans v,b.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Soft.sound (t X ((le_max_left _ _).trans v)) X)
        (sq_nonneg _)) (Nat.cast_nonneg _))⟩
  rintro ⟨c,p,u⟩
  obtain ⟨n,t⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (half_pos p)))
  refine ⟨c/2,half_pos p,fun N => ?_⟩
  obtain ⟨X,v,b⟩ := u (max n N)
  have f := t X ((le_max_left _ _).trans v)
  refine ⟨X,(le_max_right _ _).trans v,?_⟩
  rw [bill,Soft.normal,sub_mul,sub_div] at f
  unfold Soft.normal at b ⊢
  linarith only [f,b]

#print axioms negligible
#print axioms fast
#print axioms density_test
end
end GapTwo.Graded
