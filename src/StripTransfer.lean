import PartnerCredit

/-! A plug for an upper estimate on just the products lost at a
given exponent. No estimate for a pair of primes is assumed in this plug.
All uses of a distribution or sieve estimate are explicit hypotheses. -/
namespace PrimeWindows.Benchmark
open Finset Real Filter FactorRange
noncomputable section

def excludedCount (u v x : ℕ) : ℝ := chenCount x - ((pool u v x).card:ℝ)

def StripPrice (u v : ℕ) (K : ℝ) : Prop := ∀ η : ℝ, 0 < η →
  ∀ᶠ x : ℕ in atTop, excludedCount u v x ≤ (K*log ((v:ℝ)/u)+η)*forecast x

def Supply (u v : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, c*forecast x < ((pool u v x).card:ℝ)

theorem excluded_transfer {u v : ℕ} {m K c : ℝ}
    (all : LargePool m) (lost : StripPrice u v K) (slack : c < m-K*log ((v:ℝ)/u)) :
    Supply u v c := by
  let η := (m-K*log ((v:ℝ)/u)-c)/2
  have pos : 0 < η := by unfold η; linarith only [slack]
  filter_upwards [all,lost η pos,eventually_gt_atTop 1] with x h p hi
  have lt := mul_lt_mul_of_pos_right
    (show c+K*log ((v:ℝ)/u)+η < m by unfold η; linarith only [slack]) (forecast_gt hi)
  unfold excludedCount at p
  linarith only [lt,h,p]

theorem strip_wins {K₁ K₂ : ℝ} {u v : ℕ} (a : StripPrice u v K₁)
    (b : StripPrice u v K₂) : StripPrice u v (min K₁ K₂) := by
  rcases le_total K₁ K₂ with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem feed_strip {K c : ℝ} (m : ChenLi) (loss : StripPrice 3 4 K)
    (room : c < 1.2759 - K*log (4/3)) : SmallPool c := by
  have h := excluded_transfer (m := 1.2759) m loss (c := c) (by simpa using room)
  exact h.mono fun _ g => g.le

theorem solve_strip {K c a ε : ℝ} (p : CountLimit a) (m : ChenLi)
    (loss : StripPrice 3 4 K) (room : c < 1.2759-K*log (4/3))
    (pos : 0 < ε) (needed : RejectBudget a c ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve p (feed_strip m loss room) pos needed

#print axioms excluded_transfer
#print axioms feed_strip
#print axioms solve_strip
end
end PrimeWindows.Benchmark
