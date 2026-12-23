import ClassSurplus

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H : Finset ℕ} {x : ℕ} {φ : Test} {d : Data H x} {D : ∀ t, Data H t}
open TrialBounds
namespace Selective

def value (φ : Test) (d : Data H x) (S : Finset ℕ) :=
  (∑ i ∈ S, score φ d i) / (samples H x).card

theorem max_value {S : Finset ℕ} (h : S ⊆ samples H x) :
    value φ d S ≤ useful φ d := by
  unfold value useful
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (s:=S) (fun i _ => le_max_right (0:ℝ) (score φ d i))).trans
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => le_max_left _ _

theorem selected (φ : Test) (d : Data H x) :
    value φ d ((samples H x).filter (fun i => 0 < score φ d i)) = useful φ d := by
  unfold value useful
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i m; exact (max_eq_right m.le).symm
  · rename_i m; exact (max_eq_left (not_lt.mp m)).symm

theorem lower (D : ∀ t, Data H t) (x i : ℕ) {c : ℝ} {w : ℕ → ℝ}
    (h : ∀ n, cheaper (D x) n ≤ w n)
    (z : c + avg x φ (fun _ => i) w ≤ Erase.charge φ (fun _ => i) (D x)) :
    c ≤ score φ (D x) i := by
  rw [←charge_identity D] at z
  apply (le_sub_iff_add_le.mpr z).trans
  unfold score excess avg
  rw [←sum_sub_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h n) _) (Localize.nonnegative _ _ _)

theorem mass_share (adm : Admissible H) {S : Finset ℕ} (h : S ⊆ samples H x) {r c : ℝ}
    (a : r * (samples H x).card ≤ (S.card:ℝ))
    (p : 0 ≤ c) (g : ∀ i ∈ S, c ≤ score φ d i) :
    r*c ≤ useful φ d := by
  apply le_trans _ (max_value h)
  unfold value
  rw [le_div_iff₀ (Nat.cast_pos.mpr (count_samples x adm))]
  apply le_trans _ (sum_le_sum g)
  rw [sum_const,nsmul_eq_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right a p

theorem frequent (narrow : Narrow φ) (size : H.card=34) (adm : Admissible H)
    (v : RegularV D) {r c : ℝ} (p : 0<r) (q : 0<c)
    (s : ∃ᶠ x in atTop, ∃ S ⊆ samples H x, r*(samples H x).card ≤ (S.card:ℝ) ∧
      ∀ i ∈ S, c ≤ score φ (D x) i) : Meets Follows H := by
  apply holds narrow size adm v (show 0 < r*c/2 by positivity)
  apply s.mono
  rintro x ⟨S,t,w,e⟩
  exact (half_lt_self (mul_pos p q)).trans_le (mass_share adm t w q.le e)
#print axioms selected
#print axioms lower
#print axioms frequent
end Selective

end
end PrimeWindows.Gap.Frequency
