import ProfileTrim

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem trimmed_assigned {X m : ℕ} {tag : ℕ → ℕ} (h : reduced X m tag) {k : ℕ}
    (u : k < depth X) : trimmed X m k ≤ bin X tag (assign m k) := by
  obtain ⟨R,g⟩ := h
  let f (j : ℕ) := if j = assign m k then (1:ℝ) else 0
  have a : ∀ j, 0 ≤ f j := fun j => by unfold f;split <;> norm_num
  have t : (bin X tag (assign m k):ℝ) = ∑ p ∈ primes X, f (tag p) := by
    simp only [bin,f,←sum_boole]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [t,g.formula]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => a _)
  have v (i : ℕ) (_ : i ∈ range (depth X)) :
      0 ≤ (trimmed X m i:ℝ) * f (assign m i) := mul_nonneg (by positivity) (a _)
  refine le_trans ?_ (single_le_sum v (mem_range.mpr u))
  simp [f]

theorem empty_first {X m : ℕ} {tag : ℕ → ℕ} (a : 0 < m) (h : reduced X m tag) :
    bin X tag 0 = 0 := by
  obtain ⟨R,w⟩ := h
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p u
  obtain ⟨pS,z⟩ := mem_filter.mp u
  rcases w.labels p pS with b|⟨i,_,b⟩
  · unfold carry at b;omega
  · unfold assign at b;split at b <;> omega


theorem all_pairs {X m : ℕ} {tag : ℕ → ℕ} (h : reduced X m tag) {k : ℕ}
    (u : k < depth X) :
    target X k ≤ (bin X tag k:ℝ) + bin X tag (k+1) := by
  have q := trimmed_assigned h u
  refine (Nat.le_ceil _).trans ?_
  rw [←Nat.cast_add]
  apply Nat.cast_le.mpr
  change request X k ≤ _
  by_cases v : k = m+2
  · subst k
    have z := trimmed_assigned h (by omega : m+1 < depth X)
    rw [trimmed,if_pos rfl,assign,if_neg (by omega : m+2 ≠ m)] at q
    rw [trimmed,if_neg (by omega : m+1 ≠ m+2),assign,if_neg (by omega : m+1 ≠ m)] at z
    change request X (m+1) ≤ bin X tag (m+2) at z
    omega
  rw [trimmed,if_neg v,assign] at q
  split at q
  next t => subst k;omega
  next => omega

theorem witness_supply (m : ℕ) : supply (fun X => witness X m) := by
  intro k _ c w
  filter_upwards [trimmed_valid m,goes.eventually (eventually_gt_atTop k),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X u v l x
  refine le_trans ?_ (all_pairs u v)
  have q := Moving.positive x
  unfold target
  gcongr

theorem comparison {m : ℕ} (a : 0 < m) {δ : ℝ} (p : 0 < δ) (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, bin X (witness X m) 0 = 0 ∧
    ((edits X (witness X m)).card:ℝ) ≤ δ * (primes X).card ∧
    n ≤ depth X ∧ ∀ k < depth X,
       target X k ≤ (bin X (witness X m) k:ℝ) + bin X (witness X m) (k+1) := by
  filter_upwards [trimmed_valid m,trimmed_cheap m,few p,goes.eventually (eventually_ge_atTop n)] with X w v t s
  exact ⟨empty_first a w,v.trans t,s,fun _ u => all_pairs w u⟩

#print axioms trimmed_assigned
#print axioms empty_first
#print axioms all_pairs
#print axioms witness_supply
#print axioms comparison
end
end GapTwo.Profile
