module
public import StripFiber

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {i j : ℕ} {z u v δ : ℝ} {P : Finset ℕ}

def Hereditary (x : ℕ) (R : Finset ℕ) (F : ℕ → ℕ → Site H) :=
  ∀ p ∈ allPrimes x, Down x p R F

theorem total_band (h : Late x) (c : H.card=34) (v : Visible (allPrimes x) R F)
    (family : Hereditary x R F) (z : ℝ) (hu : 0 ≤ u) :
    z * (∑ i ∈ R, spend x (F i) z u) ≤ (35 * (20*Erase.scale x)^34)*(20*(u+2)) := by
  have t : z * (∑ i ∈ R, spend x (F i) z u) ≤
      ∑ p ∈ allPrimes x, ∑ i ∈ R, spend x (F i) z u * heightAt p (F i p) := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum,mul_comm z]
    apply le_of_eq_of_le rfl
    unfold spend
    split
    · rename_i m
      exact mul_le_mul_of_nonneg_left m.1 (coeff_pos _ _)
    simp
  refine t.trans ((sum_le_sum (fun p hp => per_prime v c hp (family p hp) z u)).trans ?_)
  rw [sum_comm]
  have a := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coeff_total c h v) (by norm_num : (0:ℝ) ≤ 35))
    (by positivity : 0 ≤ 20*(u+2))
  refine le_trans ?_ a
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j _
  simp only [← mul_assoc,← mul_sum]
  rw [mul_assoc (35*coeff x (F j))]
  exact mul_le_mul_of_nonneg_left (pass_sum (z-heightOf x (F j)) hu x) (mul_nonneg (by norm_num : (0:ℝ) ≤ 35) (coeff_pos x (F j)))

def axis (x : ℕ) (w : ℕ → Site H) := heightOf x w / log x
def strip (x : ℕ) (w : ℕ → Site H) (z u : ℝ) :=
  spend x w (z * log x) (u * log x) / Erase.scale x ^ 34

theorem strip_form (h : Late x) (w : ℕ → Site H) (z u : ℝ) :
    strip x w z u = if inside z u (axis x w) then coeff x w / Erase.scale x ^ 34 else 0 := by
  have lg := zero_lt_one.trans_le h.lg
  have e : inside z u (axis x w) ↔ inside (z*log x) (u*log x) (heightOf x w) := by
    unfold inside axis
    rw [div_le_iff₀ lg,le_div_iff₀ lg,add_mul]
  rw [strip,spend,← e,ite_div,zero_div]

def stripPrice := 35 * (20:ℝ)^34 * 20

theorem scale_strip (h : Late x) (c : H.card=34) (v : Visible (allPrimes x) R F)
    (family : Hereditary x R F) (z : ℝ) (hu : 0 ≤ u) :
    z * (∑ i ∈ R, strip x (F i) z u) ≤ stripPrice * (u + 2/log x) := by
  have lg := zero_lt_one.trans_le h.lg
  have a := total_band h c v family (z*log x) (mul_nonneg hu lg.le)
  have g := positive_scale h.lg
  unfold strip stripPrice
  rw [← sum_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ lg
  rw [← mul_assoc,mul_comm (log x) z]
  refine a.trans_eq ?_
  field_simp
#print axioms scale_strip

end
end PrimeWindows.Gap.Frequency
