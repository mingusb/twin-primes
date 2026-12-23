module
public import StripWeight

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

def loEdge : ℝ := 0.0599995
def hiEdge : ℝ := 0.2866

def ramp (δ y : ℝ) := min 1 (max 0 (min ((y-loEdge)/δ) ((hiEdge-y)/δ)))
def slope (K δ : ℝ) := K + K/δ

theorem ramp_bounds (δ y : ℝ) : 0 ≤ ramp δ y ∧ ramp δ y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_self (h : 0 < δ) (i : loEdge+δ ≤ u) (j : u ≤ hiEdge-δ) :
    ramp δ u = 1 := by
  apply min_eq_left
  exact le_max_of_le_right (le_min ((le_div_iff₀ h).mpr (by linarith)) ((le_div_iff₀ h).mpr (by linarith)))

theorem off_left (h : 0 < δ) (i : u ≤ loEdge) : ramp δ u = 0 := by
  have a : (u-loEdge)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h.le
  unfold ramp
  rw [max_eq_left ((min_le_left _ _).trans a),min_eq_right zero_le_one]

theorem off_right (h : 0 < δ) (i : hiEdge ≤ u) : ramp δ u = 0 := by
  have a : (hiEdge-u)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h.le
  unfold ramp
  rw [max_eq_left ((min_le_right _ _).trans a),min_eq_right zero_le_one]

theorem ramp_lip (h : 0 < δ) (a : u ≤ v) :
    |ramp δ u - ramp δ v| ≤ (v-u)/δ := by
  have p : 0 ≤ (v-u)/δ := div_nonneg (by linarith) h.le
  have b : (v-loEdge)/δ = (u-loEdge)/δ+(v-u)/δ := by ring
  have k : (hiEdge-u)/δ = (hiEdge-v)/δ+(v-u)/δ := by ring
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using p)
    ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using p)
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))))
  · rw [b,sub_add_cancel_left,abs_neg,abs_of_nonneg p]
  · rw [k,add_sub_cancel_left,abs_of_nonneg p]

theorem ramp_product (h : 0 < δ) (a : u ≤ v) (k : 0 < K)
    {b c : ℝ} (hc : |c| ≤ K) (l : |b-c| ≤ K*(v-u)) :
    |b*ramp δ u - c*ramp δ v| ≤ slope K δ*(v-u) := by
  have g := ramp_bounds δ u
  rw [show b*ramp δ u - c*ramp δ v = (b-c)*ramp δ u + c*(ramp δ u-ramp δ v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg g.1,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) g.2).trans l)
    (mul_le_mul hc (ramp_lip h a) (abs_nonneg _) k.le)).trans_eq ?_
  unfold slope
  ring
#print axioms ramp_product

end
end PrimeWindows.Gap.Frequency
