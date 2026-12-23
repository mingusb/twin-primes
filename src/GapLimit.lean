import GapDecay

/-! Replacing primality by a safe bank leaves the limiting value of
any local statistic unchanged, subject to the stated growth condition.
Both the set of translates and the test bank may vary with N. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical SingleBase Real Filter Topology
noncomputable section

def valueAt (s : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ) (N : ℕ) :=
  ∑ n ∈ s N, f N n

theorem bank_limit (s : ℕ → Finset ℕ) (t : ℕ → Screen)
    (f g : ℕ → ℕ → ℝ) (C : ℝ)
    (fits : ∀ᶠ N in atTop, usesTwo (t N) ∧
      (∀ n ∈ s N, 3 < n ∧ n+156 ≤ N) ∧
      (∀ n ∈ s N, agrees (t N) n → f N n = g N n) ∧
      (∀ n ∈ s N, |f N n-g N n| ≤ envelope C N)) :
    Tendsto (fun N => valueAt s f N - valueAt s g N) atTop (𝓝 0) := by
  have high : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have large : Tendsto (fun N : ℕ => Pom.third N) atTop atTop := tendsto_log_atTop.comp high
  have decay : Tendsto (fun N : ℕ => exp (-log (log N))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp high)
  have upper : Tendsto (fun N : ℕ => 157 * exp (-log (log N))) atTop (𝓝 0) := by
    simpa only [mul_zero] using decay.const_mul 157
  suffices bound : ∀ᶠ N : ℕ in atTop,
      |valueAt s f N-valueAt s g N| ≤ 157 * exp (-log (log N)) by
    have lower := upper.neg
    rw [neg_zero] at lower
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
      (bound.mono fun _ h => (abs_le.mp h).1)
      (bound.mono fun _ h => (abs_le.mp h).2)
  filter_upwards [fits,large.eventually (eventually_ge_atTop (max 4096 (2*(C+1)))),
    eventually_ge_atTop 3] with N ok v n
  have a : Pom.Large N := ⟨by exact_mod_cast n,(le_max_left _ _).trans v⟩
  have k := cheap_bank (le_refl 3) ok.1 a ((le_max_right _ _).trans v)
  have w := weighted_change (le_refl 3) ok.2.1 (show 0 ≤ envelope C N from (exp_pos _).le) ok.2.2.1 ok.2.2.2
  rw [mul_assoc] at w
  exact w.trans (mul_le_mul_of_nonneg_left k (by norm_num))

theorem same_limit {f g : ℕ → ℝ} {a : ℝ}
    (close : Tendsto (fun N => f N - g N) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) ↔ Tendsto g atTop (𝓝 a) := by
  constructor
  · intro h
    simpa using h.sub close
  · intro h
    simpa using close.add h

#print axioms bank_limit
#print axioms same_limit
end
end PrimeWindows.Gap
