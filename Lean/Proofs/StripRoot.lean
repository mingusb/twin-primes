module
public import StripPrime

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

def chargeAt (p : ℕ) (s : Site H) := if s = none then (1:ℝ) else |((p:ℝ)-1)⁻¹|
def coeff (x : ℕ) (w : ℕ → Site H) := ∏ p ∈ allPrimes x, chargeAt p (w p)
def heightAt (p : ℕ) (s : Site H) := if s = none then (0:ℝ) else log p
def heightOf (x : ℕ) (w : ℕ → Site H) := ∑ p ∈ allPrimes x, heightAt p (w p)

theorem coeff_pos (x : ℕ) (w : ℕ → Site H) : 0 ≤ coeff x w :=
  prod_nonneg fun _ _ => by unfold chargeAt;split <;> positivity

theorem coeff_form (x : ℕ) (w : ℕ → Site H) :
    coeff x w = (↑(num (occupied (allPrimes x) w)).totient:ℝ)⁻¹ := by
  rw [← diag (fun _ hp => (ends_rough hp).2.2)]
  apply prod_congr rfl
  intro p hp
  have h := (ends_rough hp).2.2
  have r : (1:ℝ)<p := by exact_mod_cast h.one_lt
  rw [(same (w p) h).1,chargeAt,abs_of_nonneg (by exact inv_nonneg.mpr (by linarith))]
  split <;> simp_all only [ne_eq,not_true_eq_false,ite_false]

theorem coeff_total (size : H.card=34) (h : Late x) (v : Visible (allPrimes x) R F) :
    ∑ i ∈ R, coeff x (F i) ≤ (20*Erase.scale x)^34 := by
  have b := fullNet v (@chargeAt H) (fun _ _ => by unfold chargeAt;split <;> positivity)
  have e (p : ℕ) (hp : p ∈ allPrimes x) : (∑ s : Site H, chargeAt p s) = cleanTotal H p := by
    have pr := (ends_rough hp).2.2
    have r : (1:ℝ)<p := by exact_mod_cast pr.one_lt
    rw [Fintype.sum_option,cleanSum H pr]
    simp [chargeAt,abs_of_nonneg (show 0 ≤ ((p:ℝ)-1)⁻¹ from inv_nonneg.mpr (by linarith)),one_div]
  exact b.trans ((prod_congr rfl e).le.trans (cleanBound size h.ok h.lg))

theorem coeff_remove (a : p ∈ allPrimes x) (k : j ∈ base R F p)
    (t : i ∈ group x p R F j) (m : F i p ≠ none) :
    coeff x (F i) = ((p:ℝ)-1)⁻¹ * coeff x (F j) := by
  have h : (1:ℝ)<p := by exact_mod_cast (ends_rough a).2.2.one_lt
  have e : (∏ q ∈ (allPrimes x).erase p, chargeAt q (F i q)) =
      ∏ q ∈ (allPrimes x).erase p, chargeAt q (F j q) :=
    prod_congr rfl fun q hq => congrArg _ ((mem_filter.mp t).2 q
      (mem_erase.mp hq).2 (mem_erase.mp hq).1)
  unfold coeff
  rw [← mul_prod_erase _ _ a,← mul_prod_erase (allPrimes x) (fun q => chargeAt q (F j q)) a,
    e,chargeAt,ite_eq_right m,chargeAt,ite_eq_left (mem_filter.mp k).2,one_mul,abs_of_nonneg]
  exact inv_nonneg.mpr (by linarith)

theorem height_remove (a : p ∈ allPrimes x) (k : j ∈ base R F p)
    (t : i ∈ group x p R F j) (m : F i p ≠ none) :
    heightOf x (F i) = log p + heightOf x (F j) := by
  have e : (∑ q ∈ (allPrimes x).erase p, heightAt q (F i q)) =
      ∑ q ∈ (allPrimes x).erase p, heightAt q (F j q) :=
    sum_congr rfl fun q hq => congrArg _ ((mem_filter.mp t).2 q
      (mem_erase.mp hq).2 (mem_erase.mp hq).1)
  unfold heightOf
  rw [← add_sum_erase _ _ a,← add_sum_erase (allPrimes x) (fun q => heightAt q (F j q)) a,
    e,heightAt,ite_eq_right m,heightAt,ite_eq_left (mem_filter.mp k).2,zero_add]
#print axioms coeff_total

end
end PrimeWindows.Gap.Frequency
