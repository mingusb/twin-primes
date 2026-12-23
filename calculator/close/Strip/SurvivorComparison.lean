import Strip.SurvivorMain
import Strip.SurvivorClaim
import Strip.Joint

/-! Pay the unconditional triple and near-product estimates out of
the ordinary lower-sieve main term. The only outstanding term in the
comparison is the signed sum residual. -/
namespace Strip.Survivor.Ordinary
open Finset Real Filter Classical
noncomputable section

variable {θ : ℝ}

theorem at611 : 0.705008707 < coefficient (611/1000) := by
  have l := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 721/6721)
    (by norm_num) 4
  norm_num [coefficient,Finset.sum_range_succ] at l ⊢
  linarith only [l]

theorem at612 : 0.713503247 < coefficient (612/1000) := by
  have l := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 61/561)
    (by norm_num) 4
  norm_num [coefficient,Finset.sum_range_succ] at l ⊢
  linarith only [l]

theorem at615 : 0.738652266 < coefficient (615/1000) := by
  have l := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 51/451)
    (by norm_num) 4
  norm_num [coefficient,Finset.sum_range_succ] at l ⊢
  linarith only [l]

theorem supply (p : 0 ≤ θ) (q : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop, 0.705008707*forecast X + residual X θ ≤
      ((Survivor.rows X).card:ℝ) := by
  have t := count (α:=611/1000) (by norm_num) (by norm_num) p q (sub_pos.mpr at611)
  rw [sub_sub_cancel] at t
  exact t

theorem comparison : Claim := by
  intro θ p q
  filter_upwards [supply p q,Triple.explicit,Joint.near_bound] with X u d n
  have c := positive_c₂
  have k : 0 ≤ forecast X := by unfold forecast; positivity
  linarith only [u,d,n,k]

/-- This implication holds on each sufficiently late band, with no
assertion that the signed discrepancy satisfies the displayed test. -/
theorem beats (p : 0 ≤ θ) (q : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop, -0.000189586 * forecast X < residual X θ →
      (Triple.target X).card + 5 * (Strip.rows X).card < (Survivor.rows X).card := by
  filter_upwards [comparison θ p q] with X h
  intro r
  have a : ((Triple.target X).card:ℝ) + 5*(Strip.rows X).card <
      ((Survivor.rows X).card:ℝ) := by linarith only [r,h]
  exact_mod_cast a

#print axioms at612
#print axioms at615
#print axioms supply
#print axioms comparison
#print axioms beats
end
end Strip.Survivor.Ordinary
