module
public import AggregateRows

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H : Finset ℕ} {x : ℕ} {φ : Test} {d : Data H x} {D : ∀ t, Data H t}
open TrialBounds
namespace Selective

def excess (d : Data H x) (n : ℕ) :=
  d.T n * (hits H n).card - cheaper d n

/-- A local credit. Take the positive part *after* summing on one
progression. A class with no certified lower estimate can be ignored. -/
def score (φ : Test) (d : Data H x) (i : ℕ) :=
  avg x φ (fun _ => i) (excess d)
def useful (φ : Test) (d : Data H x) :=
  (∑ i ∈ samples H x, max 0 (score φ d i)) / (samples H x).card

theorem net_le (φ : Test) (d : Data H x) :
    gain φ d (cheaper d) ≤ useful φ d := by
  change (∑ n ∈ activeSet H φ x, densityAt H φ x n * excess d n) ≤ _
  rw [pooled]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => le_max_right _ _)
    (by positivity : (0:ℝ) ≤ (samples H x).card)

theorem dominates (φ : Test) (d : Data H x) (i : ℕ) :
    max 0 (score φ d i) ≤
      avg x φ (fun _ => i) (fun n => max 0 (excess d n)) := by
  unfold score avg
  apply max_le
  · exact sum_nonneg (fun n _ => mul_nonneg (Localize.nonnegative _ _ _) (le_max_left _ _))
  exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (le_max_right _ _)
    (Localize.nonnegative _ _ _))

theorem pay_useful (size : H.card=34) (d : Data H x) (φ : Test) :
    useful φ d ≤ 58.535337766 * (alt φ d).pairMass := by
  have u := div_le_div_of_nonneg_right
    (sum_le_sum (s:=samples H x) fun i _ => dominates φ d i)
    (by positivity : (0:ℝ) ≤ (samples H x).card)
  rw [←pooled] at u
  apply u.trans
  change _ ≤ 58.535337766 * energy ((activeSet H φ x).filter fun n => 1 < (hits H n).card)
    (densityAt H φ x) d.y₁
  rw [energy,sum_filter,mul_sum]
  apply sum_le_sum
  intro n hn
  have t : max 0 (excess d n) ≤
      if 1 < (hits H n).card then 58.535337766*(d.y₁ n)^2 else 0 :=
    max_le (by split <;> positivity) (per_cost size d n hn)
  refine (mul_le_mul_of_nonneg_left t (density_pos H φ x n)).trans_eq ?_
  split <;> ring

theorem holds (narrow : Narrow φ) (size : H.card=34) (adm : Admissible H)
    (v : RegularV D) {η : ℝ} (p : 0 < η)
    (t : ∃ᶠ x in atTop, η < useful φ (D x)) : Meets Follows H := by
  have b : 0 < η/58.535337766 := by positivity
  have enough := remove_approx b size v
  obtain ⟨K,_,m⟩ := v
  have z : Limited D := ⟨size,K,m.mono (fun _ k => k.bounded)⟩
  refine general b adm narrow z (t.mono ?_) enough
  intro x a
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 58.535337766),mul_comm]
  exact lt_of_lt_of_le a (pay_useful size (D x) φ)


end Selective

end
end PrimeWindows.Gap.Frequency
