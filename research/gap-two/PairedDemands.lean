import PairedPlace

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

variable {m X : ℕ} {z C : ℝ} {tag : ℕ → ℕ}

theorem lead_counts (p : 0<m) (h : placed m X z C tag) (b : m < depth X) :
    bin X tag m = portion m X z C ∧ bin X tag (m+1) = portion m X (0.34325-z) 0 := by
  have g := placed_bin h (by omega : m-1 < depth X)
  rw [pieces,if_pos (by omega : m-1+1=m),show m-1+1=m by omega] at g
  exact ⟨g, by rw [placed_bin h b,pieces,if_neg (by omega),if_pos rfl]⟩

theorem other_pair (h : placed m X z C tag) {k : ℕ} (u : k < depth X) (b : k ≠ m)
    (i : k+1=m → request X k ≤ portion m X z C) :
    Profile.target X k ≤ (bin X tag k:ℝ) + bin X tag (k+1) := by
  apply (Nat.le_ceil _).trans
  rw [←Nat.cast_add]
  apply Nat.cast_le.mpr
  change request X k ≤ _
  rw [placed_bin h u,pieces]
  split
  next e => exact (i e).trans (Nat.le_add_left _ _)
  next =>
    rw [trimmed]
    split
    next j =>
      subst k
      have t := placed_bin h (by omega : m+1 < depth X)
      rw [pieces,if_neg (by omega : m+1+1≠m),if_neg (by omega : m+1≠m),trimmed,
        if_neg (by omega : m+1 ≠ m+2)] at t
      change bin X tag (m+2) = request X (m+1) at t
      rw [t]
      omega
    next => omega

theorem supply_model (g : Plan m z C) : supply (model m z C) := by
  intro k _ c w
  by_cases b : k=m
  · subst k
    filter_upwards [valid g,goes.eventually (eventually_gt_atTop m),
      covers (C:=C) (z:=z) m w] with X s d r
    obtain ⟨u,v⟩ := lead_counts g.pos s.1 d
    rw [u,v]
    exact le_trans (by rw [unitAt]; exact le_of_eq (by ring)) r
  have prev : ∀ᶠ X : ℕ in atTop, k+1=m → request X k ≤ portion m X z C := by
    by_cases p : k+1=m
    · subst m
      filter_upwards [previous (C:=C) k g.slope] with X t
      exact fun _ => t
    exact Eventually.of_forall (fun _ q => (p q).elim)
  filter_upwards [valid g,goes.eventually (eventually_gt_atTop k),prev,
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X s d r l x
  refine le_trans ?_ (other_pair s.1 d b r)
  have q := Moving.positive x
  unfold Profile.target
  gcongr

#print axioms lead_counts
#print axioms other_pair
#print axioms supply_model
end
end GapTwo.Paired
