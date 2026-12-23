import RampLog

/-! Relate a rational grid point to the smooth cutoff used in the analytic upper-bound certificates. -/
namespace PrimeWindows.Brun
open Finset

open checks Real
noncomputable section

def stage (v : ℝ) := max 0 (min 1 ((v-43.399)/0.35))

def cubic (x : ℝ) := x^2*(3-2*x)

def ramp (v : ℝ) := cubic (stage v)

theorem stages (v : ℝ) : 0 ≤ stage v ∧ stage v ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem stage_mono : Monotone stage := by
  intro a b h
  exact max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (by norm_num)))

theorem rise {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ 1) :
    cubic x ≤ cubic y := by
  have h : 0 ≤ y := a.trans b
  have u : x ≤ 1 := b.trans c
  have t : 0 ≤ x*(1-x)+y*(1-y)+(x*(1-y)+y*(1-x))/2 := by
    have := sub_nonneg.mpr u
    have := sub_nonneg.mpr c
    positivity
  unfold cubic
  linarith only [mul_nonneg (sub_nonneg.mpr b) t]

theorem cutoff_nonneg (v : ℝ) : 0 ≤ ramp v := by
  have a := (stages v).1
  have b := (stages v).2
  exact mul_nonneg (sq_nonneg _) (by linarith only [b])

theorem cutoff_mono : Monotone ramp := by
  intro x y h
  exact rise (stages x).1 (stage_mono h) (stages y).2

theorem full {v : ℝ} (h : 43.749 ≤ v) : ramp v = 1 := by
  unfold ramp stage cubic
  rw [min_eq_left (show (1:ℝ) ≤ (v-43.399)/0.35 by norm_num at h ⊢; linarith),max_eq_right zero_le_one]
  norm_num

theorem fraction {q P : ℕ} (v : ℝ) (b : (0:ℝ) < q)
    (g : (437491167594:ℝ)/10^10 - (P:ℝ)/q ≤ v) :
    ((min (3500000000*q) (3501167594*q-10^10*P):ℕ):ℝ) /
      (↑(3500000000*q:ℕ):ℝ) ≤ stage v := by
  have pos : (0:ℝ) < ↑(3500000000*q:ℕ) := by rw [Nat.cast_mul]; positivity
  by_cases ok : 10^10*P ≤ 3501167594*q
  · apply le_trans _ (le_max_right _ _)
    apply le_min
    · exact (div_le_iff₀ pos).mpr (by rw [one_mul]; exact_mod_cast min_le_left _ _)
    · apply (div_le_iff₀ pos).mpr
      apply (Nat.cast_le.mpr (min_le_right _ _)).trans
      rw [Nat.cast_sub ok]
      push_cast
      field_simp at g
      norm_num at g ⊢
      linarith only [g]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge ok),min_eq_right (Nat.zero_le _),
      Nat.cast_zero,zero_div]
    exact (stages v).1

theorem fraction_bound {p : ℕ} (hp : 0 < p) (h : p ≤ Y) :
    0 < denom p ∧ numer p ≤ denom p ∧
    cubic ((numer p:ℝ) / denom p) ≤ ramp (log p) := by
  obtain ⟨b,g⟩ := drop hp h
  refine ⟨?_, min_le_left _ _,rise (by positivity) (fraction _ b g) (stages _).2⟩
  have : 0 < bot (Y-p) (Y+p) := Nat.cast_pos.mp b
  unfold denom
  positivity

#print axioms fraction_bound
end

end PrimeWindows.Brun
