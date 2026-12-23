module
public import LiftStable

@[expose] public section


/-! Certified bounds under errors in the values of the generating function.
The error hypothesis is absolute, not relative. No estimate of prime
distribution is assumed in the exact-input result. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def estimate (m : ℕ) (r : ℝ) (X : ℕ) := extrapolate (fun t => Soft.mass t X) m r
def bias (m : ℕ) (r : ℝ) (X : ℕ) := (X:ℝ)*r^(m+1)/gain m
def accurate (X m : ℕ) (r δ : ℝ) (f : ℝ → ℝ) :=
  ∀ j : ℕ, j ≤ m → |f (r/2^j) - Soft.mass (r/2^j) X| ≤ δ

theorem difference (d X : ℕ) (r : ℝ) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) r X =
      debt (2*d+1) r X / gain (2*d+1) := by
  have h := zero_lt_one.trans_le (gain_ge (2*d+1))
  rw [estimate,odd,breakdown]
  field_simp
  ring

theorem monotone {r : ℝ} (u : 0 ≤ r) (X : ℕ) :
    Monotone (fun d => estimate (2*d+1) r X) := by
  intro a b h
  have p : 2*a+1 ≤ 2*b+1 := by omega
  have q := (div_le_div_of_nonneg_right (debt_mono u X p) (zero_le_one.trans (gain_ge (2*b+1)))).trans
    (div_le_div_of_nonneg_left (debt_nonnegative u (2*a+1) X) (zero_lt_one.trans_le (gain_ge _)) (gain_mono p))
  rw [←difference,←difference] at q
  dsimp only
  linarith only [q]

theorem faithful {d X : ℕ} {r : ℝ} (u : 0 ≤ r) (v : r ≤ 1) :
    0 ≤ ((Soft.twins X).card:ℝ) - estimate (2*d+1) r X ∧
      ((Soft.twins X).card:ℝ) - estimate (2*d+1) r X ≤ bias (2*d+1) r X := by
  rw [difference,bias]
  have p := zero_le_one.trans (gain_ge (2*d+1))
  exact ⟨div_nonneg (debt_nonnegative u _ _) p,
    div_le_div_of_nonneg_right (remainder u v _ _) p⟩




#print axioms monotone
end
end GapTwo.Lift
