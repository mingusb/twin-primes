import ShiftTrim

/-! Robust ranges for *all* smaller odd marks, not only a dyadic
prime mark. Exponents are to base X. Each additive sigma absorbs a
constant factor and any fixed polylogarithmic change of scale. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section

def sigma (ε : ℝ) := loss ε / 100

variable {t ε : ℝ}

theorem width_lower (h : Range t ε) :
    1/4 + 3*ε/2 ≤ room t ε ∧ room t ε + t ≤ 4/7-ε := by
  unfold room level
  constructor <;> linarith [h.lower,h.upper]

theorem dyadic_medium (h : Range t ε) {n : ℝ}
    (l : loss ε ≤ n) (u : n ≤ 1/4) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = room t ε ∧
    ∀ n' q r s y : ℝ, |n'-n| ≤ sigma ε → q ≤ a+sigma ε →
      r ≤ t+sigma ε → s ≤ b+sigma ε → |y-1| ≤ sigma ε →
      q ≤ n'-y*sigma ε ∧ 2*n'+r+2*s ≤ y*(1-15*sigma ε) ∧
      2*n'+5*r+2*s ≤ y*(2-40*sigma ε) := by
  refine ⟨n-loss ε/2,room t ε-(n-loss ε/2),?_⟩
  have w := (width_lower h).1
  have p := h.positive
  have z := h.lower
  have v := h.upper
  unfold loss at l ⊢
  refine ⟨by linarith,by linarith,by ring,?_⟩
  intro n' q r s y len j k i prod
  obtain ⟨al,ar⟩ := abs_le.mp len
  obtain ⟨yl,yr⟩ := abs_le.mp prod
  have g : y*sigma ε ≤ 2*sigma ε := by
    have sy : y ≤ 2 := by unfold sigma loss at yr;linarith
    exact mul_le_mul_of_nonneg_right sy (by unfold sigma loss; positivity)
  unfold room level at i
  unfold sigma loss at al ar yl yr j k i g ⊢
  refine ⟨by linarith,by linarith,by linarith⟩

theorem dyadic_long (h : Range t ε) {q r m y : ℝ}
    (l : q ≤ room t ε + sigma ε) (u : r ≤ t + sigma ε)
    (a : m ≤ 11 * loss ε) (b : 1 - m - sigma ε ≤ y) :
    let δ := q + r - y/2
    4*δ + ε ≤ r ∧ 2*δ + ε ≤ q/2 ∧
    q+r ≤ (2/3-1/20)*y ∧ q+r ≤ y-1/3 := by
  have p := h.positive
  have z := h.lower
  have v := h.upper
  dsimp only
  unfold room level at l
  unfold sigma loss at l u b
  unfold loss at a
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The old 11/20 singleton level is strictly improved on the
interior of the marked interval in the limit of zero slack. -/
theorem level_gain (h : Range t ε) :
    level t ε - 11/20 = 3/2*(3/10-t) - ε ∧
    ε/2 ≤ level t ε - 11/20 ∧ level t ε - 11/20 ≤ 3/140 - ε := by
  unfold level
  exact ⟨by ring,by linarith [h.upper],by linarith [h.lower]⟩

#print axioms dyadic_medium
#print axioms dyadic_long
#print axioms level_gain


end
end PrimeWindows.FixedShift
