import LiftStable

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

theorem interval {d X : ℕ} {r δ : ℝ} {f : ℝ → ℝ}
    (u : 0 ≤ r) (v : r ≤ 1) (e : accurate X (2*d+1) r δ f) :
    extrapolate f (2*d+1) r - sensitivity (2*d+1)*δ ≤ ((Soft.twins X).card:ℝ) ∧
    ((Soft.twins X).card:ℝ) ≤ extrapolate f (2*d+1) r +
      sensitivity (2*d+1)*δ + bias (2*d+1) r X := by
  have g := faithful (d:=d) (X:=X) u v
  obtain ⟨l,h⟩ := abs_le.mp (propagated f (fun t => Soft.mass t X) (2*d+1) r δ e)
  unfold estimate at g
  constructor <;> linarith only [l,h,g.1,g.2]

def order (X : ℕ) := 2*depth X+1

theorem rounding {X : ℕ} {r : ℝ} {f : ℝ → ℝ}
    (u : 0 ≤ r) (v : r ≤ 1/2) (e : accurate X (order X) r (1/20) f) :
    |extrapolate f (order X) r - ((Soft.twins X).card:ℝ)| < 1/2 := by
  have g := interval (d:=depth X) u (by linarith : r ≤ 1) e
  have w := stable (order X)
  have a : 4 ≤ order X + 1 := by unfold order depth;omega
  have b : bias (order X) r X ≤ 1/16 := by
    have d := dominates X
    have h : 0 < gain (order X) := (Nat.cast_nonneg _).trans_lt d
    rw [bias,div_le_iff₀ h]
    have t := (pow_le_pow_left₀ u v (order X+1)).trans
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) a)
    unfold order at *
    linarith only [d,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) X)]
  unfold order at *
  rw [abs_lt]
  constructor <;> linarith only [g.1,g.2,w,b]

#print axioms monotone
#print axioms interval
#print axioms rounding
end
end GapTwo.Lift
