module
public import GapSmallFactors

@[expose] public section


/-! Work with two roots in a second moment. After conditioning at
one small prime, the remaining covariance can have either sign. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

structure Section (L t : ℝ) where
  plain : ℝ
  matched : ℝ
  sites : Finset ℕ
  other : ℕ → ℝ
  cap : ℝ
  lip : |plain - matched| ≤ L*t
  lift : ∀ j ∈ sites, |other j| ≤ cap
  total : sites.card * cap ≤ L

def r (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
def remnant (p : ℕ) : ℝ := (r p)^2 / p

def Section.value {L t : ℝ} (u : Section L t) (p : ℕ) :=
  u.plain-u.matched+r p*(∑ j ∈ u.sites, u.other j)

theorem Section.control {L t : ℝ} (u : Section L t) {p : ℕ} (hp : 1 < p) :
    |u.value p| ≤ L*(t+r p) := by
  have m : (1:ℝ) < p := by exact_mod_cast hp
  have nr : 0 ≤ r p := inv_nonneg.mpr (sub_nonneg.mpr m.le)
  have h := folded nr u.lip u.lift
  rw [mul_add,mul_comm L (r p)]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left u.total nr))

structure FoldedMoment (L t C : ℝ) where
  rows : Finset ℕ
  coeff : ℕ → ℝ
  left : ℕ → Section L t
  right : ℕ → Section L t
  total : (∑ j ∈ rows, |coeff j|) ≤ C

namespace FoldedMoment
variable {L t C : ℝ} (m : FoldedMoment L t C)

def term (p : ℕ) := (∑ j ∈ m.rows, m.coeff j * ((m.left j).value p * (m.right j).value p)) / p

theorem estimate {p : ℕ} (hp : 1 < p) (pos : 0 ≤ C) :
    m.term p ≤ (2*C*L^2) * (t^2/p + remnant p) := by
  have a : (∑ j ∈ m.rows, m.coeff j * ((m.left j).value p * (m.right j).value p)) ≤
      C*(L*(t+r p))^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right m.total (sq_nonneg (L*(t+r p))))
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    apply le_trans (le_abs_self _)
    have x := (m.left j).control hp
    have z := (m.right j).control hp
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul x z (abs_nonneg _) ((abs_nonneg _).trans x)) (abs_nonneg _)
  have b : C*(L*(t+r p))^2 ≤ 2*C*L^2*(t^2+(r p)^2) := by
    nlinarith only [mul_nonneg (mul_nonneg pos (sq_nonneg L)) (sq_nonneg (t-r p))]
  unfold term remnant
  rw [←add_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (a.trans b) (Nat.cast_nonneg p)

#print axioms estimate
end FoldedMoment
end
end PrimeWindows.Gap.Bare
