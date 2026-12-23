module
public import PolePrice

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

/-- Centre of mass of the weight 1 - cut on [0,h]. -/
def m : ℝ := 3*h/10
def value : ℝ := 10755578067489094261050469/22686608324575638172798000000
def slope : ℝ := -52973972612206224766401838189/2548704212183083872006627648010000
def line (t : ℝ) := value + slope*(t-m)

def smaller (t : ℝ) :=
  ((U+t-s)+eps*(1-t/8)*(U+t)+(r-eps*s)*(1-t/8)+eps*r*(1-t/4))/(U+t)^3

theorem lower {t : ℝ} (ht : 0 ≤ t) : smaller t ≤ factor t := by
  have hu : 0 < U+t := add_pos_of_pos_of_nonneg U0 ht
  have he : 0 < eps := by norm_num [eps]
  have hr : 0 < r := by norm_num [r]
  have hc : 0 ≤ r-eps*s := by norm_num [r,eps,s]
  have b (n : ℝ) : 1-t/n ≤ exp (-t/n) := by
    convert Real.add_one_le_exp (-t/n) using 1
    ring
  have k : exp (-t/4) = exp (-t/8)*exp (-t/8) := by rw [← exp_add]; congr 1; ring
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b 8) he.le) hu.le
  have d := mul_le_mul_of_nonneg_left (b 8) hc
  have f := mul_le_mul_of_nonneg_left (b 4) (mul_pos he hr).le
  rw [k] at f
  unfold smaller factor
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [a,d,f]

def residual (t : ℝ) :=
  52973972612206224766401838189/2548704212183083872006627648010000*t^2 +
  2961060057123165944765851081445822533/1274352106091541936003313824005000000000*t +
  39224271444472656500354935019379510960725367/637176053045770968001656912002500000000000000

theorem tangent {t : ℝ} (ht : 0 ≤ t) : line t ≤ factor t := by
  apply le_trans _ (lower ht)
  have hu : 0 < U+t := add_pos_of_pos_of_nonneg U0 ht
  have hq : 0 ≤ (t-m)^2*residual t := by unfold residual; positivity
  unfold smaller
  rw [le_div_iff₀ (by positivity)]
  have ident : ((U+t-s)+eps*(1-t/8)*(U+t)+(r-eps*s)*(1-t/8)+eps*r*(1-t/4)) -
      line t * (U+t)^3 = (t-m)^2 * residual t := by
    unfold line m h value slope residual U s eps r
    ring
  rw [← sub_nonneg,ident]
  exact hq

theorem weighted {t : ℝ} (ht : t ∈ Icc 0 h) :
    (1-cubic (t/h))*line t ≤ factor t - cut t * factor t := by
  have l : t/h ≤ 1 := (div_le_iff₀ h0).mpr (by rw [one_mul];exact ht.2)
  have b := div_nonneg ht.1 h0.le
  have h1 := rise b l le_rfl
  norm_num [show cubic 1 = 1 by norm_num [cubic]] at h1
  have k : cut t = cubic (t/h) := by
    unfold cut ramp stage
    rw [add_sub_cancel_left]
    exact congrArg cubic ((congrArg (max (0:ℝ)) (min_eq_right l)).trans (max_eq_right b))
  rw [k]
  linarith only [mul_le_mul_of_nonneg_left (tangent ht.1) (sub_nonneg.mpr h1)]

#print axioms tangent
#print axioms weighted

end
end PrimeWindows.Brun.Pole
