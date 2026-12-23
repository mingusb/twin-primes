module
public import StripUniform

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

open TrialBounds
variable {d : Data H x} {D : ∀ t, Data H t} {β : ℝ}

open Bare.Price

def cheaper (d : Data H x) (n : ℕ) := min (d.W n) (TrialBounds.changed d n)
def gain (φ : Test) (d : Data H x) (w : ℕ → ℝ) :=
  ∑ n ∈ activeSet H φ x, densityAt H φ x n * (d.T n * (hits H n).card - w n)

theorem gain_mono (φ : Test) (d : Data H x) {w v : ℕ → ℝ} (a : ∀ n, w n ≤ v n) :
    gain φ d v ≤ gain φ d w :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (sub_le_sub_left (a n) _) (density_pos _ _ _ _)

theorem best_of_two (φ : Test) (d : Data H x) :
    max (gain φ d d.W) (gain φ d (TrialBounds.changed d)) ≤ gain φ d (cheaper d) :=
  max_le (gain_mono φ d (fun _ => min_le_left _ _)) (gain_mono φ d (fun _ => min_le_right _ _))

theorem cost_core {s : Trial H} {m : Border} {C : ℝ}
    (ok : lastTest m C) (safe : C ≤ 58.535337766) (link : Linked s m)
    (size : H.card=34) (n : ℕ) (hn : n ∈ s.s) :
    s.t n * (hits H n).card - s.w n ≤
    if 1 < (hits H n).card then 58.535337766*(s.y n)^2 else 0 := by
  split
  next =>
    obtain ⟨z,u,w,a,b,c⟩ := link n hn
    by_cases q : 0 ≤ s.t n
    · have h : (hits H n).card ≤ H.card := card_le_card (filter_subset _ _)
      have count : ((hits H n).card:ℝ) ≤ 34 := by exact_mod_cast (h.trans size.le)
      have bd := (large_price ok (s.y n) z (s.v n) u).trans
        (mul_le_mul_of_nonneg_right safe (sq_nonneg _))
      linarith only [a,b,c,bd,mul_le_mul_of_nonneg_left count q]
    exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge q)
      (Nat.cast_nonneg _)).trans (s.ordinary n hn))).trans (mul_nonneg (by norm_num) (sq_nonneg _))
  next a =>
    rcases Nat.eq_zero_or_pos (hits H n).card with h|h
    · rw [h,Nat.cast_zero,mul_zero]
      exact sub_nonpos.mpr (s.ordinary _ hn)
    rw [show (hits H n).card = 1 by omega,Nat.cast_one,mul_one]
    exact sub_nonpos.mpr (s.minor _ hn)

theorem per_cost (size : H.card=34) (d : Data H x) (n : ℕ) (hn : n ∈ activeSet H φ x) :
    d.T n * (hits H n).card - cheaper d n ≤
    if 1 < (hits H n).card then 58.535337766*(d.y₁ n)^2 else 0 := by
  unfold cheaper
  rcases le_total (d.W n) (TrialBounds.changed d n) with hs|hs
  · rw [min_eq_left hs]
    exact cost_core full_source (by norm_num) (base_link φ d) size n hn
  rw [min_eq_right hs]
  exact cost_core fresh_price le_rfl (alt_link φ d) size n hn

theorem pay (size : H.card=34) (d : Data H x) (φ : Test) :
    gain φ d (cheaper d) ≤ 58.535337766 * (alt φ d).pairMass := by
  change _ ≤ 58.535337766 * energy ((activeSet H φ x).filter fun n => 1 < (hits H n).card)
    (densityAt H φ x) d.y₁
  rw [energy,sum_filter,mul_sum]
  apply sum_le_sum
  intro n hn
  have m := mul_le_mul_of_nonneg_left (per_cost size d n hn) (density_pos H φ x n)
  refine m.trans_eq ?_
  split <;> ring
#print axioms pay

end
end PrimeWindows.Gap.Frequency
