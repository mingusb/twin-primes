import PairedMargin

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- The examples also meet the separate two-almost-prime bound. -/
def baseCheck (s : ℕ → ℕ → ℕ) (q : ℝ) :=
  ∀ᶠ X : ℕ in atTop, q*forecast X ≤ (bin X (s X) 0:ℝ)+bin X (s X) 1

theorem actual_base : baseCheck (fun _ => degree) 0.343248 := by
  filter_upwards [Chen.chen] with X h
  rw [two_bins,Nat.cast_add] at h
  exact h

theorem base_model {m : ℕ} {z C : ℝ} (g : Plan m z C) :
    baseCheck (model m z C) 0.34325 := by
  have k : ∀ᶠ X : ℕ in atTop, 0+1=m → request X 0 ≤ portion m X z C := by
    by_cases p : 0+1=m
    · subst m
      filter_upwards [previous (C:=C) 0 g.slope] with X t
      exact fun _ => t
    exact Eventually.of_forall (fun _ q => (p q).elim)
  filter_upwards [valid g,goes.eventually (eventually_gt_atTop 0),k] with X h j u
  simpa [Profile.target] using other_pair h.1 j g.pos.ne u

#print axioms actual_base
#print axioms base_model
end
end GapTwo.Paired
