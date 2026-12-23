module
public import WheelCenters
public import BrunTail

@[expose] public section


/-! Price the known sum of centres once per decade. The supporting
line for the reciprocal function is evaluated at the estimated mean,
not at a hypothetical list of evenly spaced twin primes. -/
namespace PrimeWindows.Brun
open Finset

noncomputable section

def slope (r t : ℝ) := 2 - 2*t^2/r^2
def level (r t : ℝ) := 2*(r^2+t^2)/r

theorem under {x r : ℝ} (hx : 1 < x) (hr : 0 < r) (t : ℝ) :
    level r t + slope r t * (x-r) ≤
      t^2 * (1/(x-1) + 1/(x+1)) + 2*x := by
  have p : 0 < x := by linarith
  have u : 0 < x-1 := by linarith
  calc
    _ ≤ t^2 * (2/x) + 2*x := by
      unfold level slope
      field_simp
      nlinarith only [sq_nonneg (t*(x-r))]
    _ ≤ _ := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
      field_simp
      linarith

def anchor (a b z t : ℕ) :=
  if t ≤ a+z then a+z else max 1 (min t (b-z))

theorem anchor_pos {a : ℕ} (ha : 0 < a) (b z t : ℕ) : 0 < anchor a b z t := by
  unfold anchor
  split <;> omega

theorem correction {a b z t : ℕ} {s : Finset ℕ} (ha : 0 < a) (ht : 0 < t)
    (e : Enclosed s a b z) :
    0 ≤ slope (anchor a b z t) t *
      (((∑ x ∈ s, x : ℕ):ℝ) - s.card*(anchor a b z t:ℝ)) := by
  obtain ⟨lo,hi⟩ := e
  have rp : 0 < (anchor a b z t:ℝ) := by exact_mod_cast anchor_pos ha b z t
  have up : (∑ x ∈ s, x) ≤ s.card*(b-z) := by
    rw [Nat.mul_sub]
    exact Nat.le_sub_of_add_le hi
  unfold anchor at rp ⊢
  by_cases k : t ≤ a+z
  · rw [ite_eq_left k] at rp ⊢
    have r : (t:ℝ) ≤ ↑(a+z:ℕ) := by exact_mod_cast k
    apply mul_nonneg _ (sub_nonneg.mpr (by exact_mod_cast lo))
    unfold slope
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r 2) (by norm_num)
  · rw [ite_eq_right k] at rp ⊢
    by_cases k : t ≤ b-z
    · rw [min_eq_left k,max_eq_right ht]
      have tj : 0 < (t:ℝ) := by exact_mod_cast ht
      rw [show slope t t = 0 by unfold slope; field_simp; ring,zero_mul]
    · have w : max 1 (min t (b-z)) ≤ t := by omega
      have y : (∑ x ∈ s, x) ≤ s.card*(max 1 (min t (b-z))) :=
        up.trans (Nat.mul_le_mul_left _ (by omega))
      apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (by exact_mod_cast y))
      unfold slope
      rw [sub_nonpos,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ rp.le (by exact_mod_cast w) 2) (by norm_num)

end

end PrimeWindows.Brun
