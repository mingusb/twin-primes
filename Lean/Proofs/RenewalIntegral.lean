module
public import RenewalLaw

@[expose] public section

namespace PrimeWindows.Gap.Renewal.Buchstab
open Real Set MeasureTheory Knots
noncomputable section
set_option maxHeartbeats 1250000

def integrand (t : ℝ) := density t * exp (15*t)
def smooth (x : ℝ) := kernel x * ∫ t in (1:ℝ)..max 1 x, integrand t
def H (y x r : ℝ) := density (x/y-r) * kernel r
def projected (p : Cubic) (y x : ℝ) := curve p x * smooth (x/y)

theorem rep {y x : ℝ} (pos : 0 < y) (h : y ≤ x) :
    smooth (x/y) = part (H y) y x := by
  have u : 1 ≤ x/y := (one_le_div pos).mpr h
  have a : (∫ t in (1:ℝ)..x/y, integrand t) =
      ∫ t in (0:ℝ)..x/y-1, integrand (x/y-t) := by
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  unfold smooth part
  rw [max_eq_right u,a,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [integrand,H,kernel]
  rw [mul_left_comm,←exp_add,show -15*(x/y)+15*(x/y-t) = -15*t by ring]

theorem integrable_density : Continuous integrand :=
  continuous_density.mul (by fun_prop)
theorem cont : Continuous smooth :=
  (show Continuous kernel by unfold kernel; fun_prop).mul
    ((intervalIntegral.continuous_primitive (μ:=volume)
      (fun a b => integrable_density.intervalIntegrable a b) 1).comp
        (show Continuous (fun t : ℝ => max 1 t) by fun_prop))

theorem present (y x : ℝ) : Contribution density (H y x) (x/y) := by
  have a : Continuous (H y x) :=
    (continuous_density.comp (show Continuous (fun r => x/y-r) by fun_prop)).mul
      (by unfold kernel; fun_prop)
  exact ⟨fun u v _ _ _ => a.intervalIntegrable u v,fun _ _ => le_rfl⟩

theorem parts (p : Cubic) {y : ℝ} (pos : 0 < y) :
    Density p density (H y) (projected p y) y := by
  refine ⟨?_,?_,fun x _ => present y x,?_⟩
  · intro a b ha hb _
    have t : Continuous (fun x => smooth (x/y)) :=
      cont.comp (continuous_id.div_const y)
    exact (on_range p ha hb).mul_continuousOn t.continuousOn
  · intro x _ h
    have w : x/y ≤ 1 := (div_le_one pos).mpr h.le
    rw [projected,smooth,max_eq_left w,intervalIntegral.integral_same,mul_zero,mul_zero]
  · intro x h
    exact le_of_eq (congrArg (fun q => curve p x*q) (rep pos h.1))

theorem positive (x : ℝ) : 0 ≤ smooth x := by
  apply mul_nonneg (exp_pos _).le
  apply intervalIntegral.integral_nonneg (le_max_left ..)
  exact fun t _ => mul_nonneg (nonneg _ _) (exp_pos _).le

def threshold (i : ℕ) := T * cut (i+1)
def integral (a : Line) (i : ℕ) :=
  ((∫ t in (0:ℝ)..Y, actual (poly a) (threshold i) t) +
   (∫ t in ((band i).2:ℝ)..Y, projected (poly a) (threshold i) t)) / ((T:ℝ)*K)

theorem all : ValidInput integral := by
  intro i hi a _
  have ty : 0 < (T:ℝ) := by norm_num [T]
  have ky : 0 < (K:ℝ) := by norm_num [K]
  have pos : 0 < threshold i := mul_pos ty (cut_pos _)
  have hz : ((band i).2:ℝ) ≤ Y := by
    obtain ⟨_,sz,l,u⟩ := cover_band hi
    have c := l.trans u
    exact c.trans (by exact_mod_cast (show (band i).1 ≤ Y by unfold Y;omega))
  refine ⟨?_,density,H (threshold i),projected (poly a) (threshold i),
    density_law,parts _ pos,?_⟩
  · unfold integral
    have nn (x : ℝ) : 0 ≤ curve (poly a) x := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    apply div_nonneg _ (by positivity)
    apply add_nonneg
    · exact intervalIntegral.integral_nonneg (Nat.cast_nonneg _)
        (fun t _ => mul_nonneg (nn t) (exp_pos _).le)
    · exact intervalIntegral.integral_nonneg hz
        (fun t _ => mul_nonneg (nn t) (positive _))
  · rw [integral,mul_assoc,div_mul_cancel₀ _ (by positivity : (T:ℝ)*K ≠ 0)]
    exact le_rfl

#print axioms all
end
end PrimeWindows.Gap.Renewal.Buchstab
