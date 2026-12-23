import MultiUniform

namespace GapTwo.Multi
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
open GapTwo.Composite
noncomputable section

/-- A collection of (scale, upper bound) pairs, finite or infinite,
on the same interval. The unit of the upper bound is M/L. -/
def meets (E : Set (ℝ × ℝ)) (X : ℕ) (tag : ℕ → ℕ) :=
  ∀ z ∈ E, observed X tag z.1 ≤ z.2 * resolution X

def forces (E : Set (ℝ × ℝ)) (q x : ℝ) :=
  ∀ s, checks s q → ∀ᶠ X : ℕ in atTop,
    meets E X (s X) → x*forecast X < bin X (s X) 0

theorem individual {s : ℕ → ℕ → ℕ} {a q x b : ℝ} (h : checks s q) (p : 0 < a)
    (e : b < critical a (q-x)) :
    ∀ᶠ X : ℕ in atTop, observed X (s X) a ≤ b*resolution X →
      x*forecast X < bin X (s X) 0 := by
  have u : x+2*b/a < allowance a q := by
    rw [critical,allowance] at e
    rw [allowance,← lt_sub_iff_add_lt',div_lt_iff₀ p]
    linarith only [e]
  obtain ⟨k,c,l,r,v⟩ := usable p u
  filter_upwards [partners_table h.1 p l r,v,h.2.2,
    Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X w t base j y
  intro m
  have g := algebra p j (Moving.positive y) (by positivity) base w t
  have z := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2*Drift.scale X/a)
  rw [show 2*Drift.scale X/a*(b*resolution X)=2*b/a*forecast X by
    unfold resolution;field_simp] at z
  unfold observed at z
  linarith only [z,g]

theorem best_single {E : Set (ℝ × ℝ)} {q x a₀ A : ℝ} (p : 0 < a₀) (w : a₀ ≤ A)
    (scales : ∀ z ∈ E, z.1 ∈ Set.Icc a₀ A) (l : 0 ≤ x) (u : x ≤ q) :
    forces E q x ↔ ∃ z ∈ E, z.2 < critical z.1 (q-x) := by
  constructor
  · intro f
    by_contra! k
    have v := sub_nonneg.mpr u
    have c : checks (tableAt x (q-x)) q := by
      refine ⟨adjacent l v,similar l v,?_⟩
      simpa using two_base l v
    obtain ⟨X,⟨⟨⟨b,y⟩,h⟩,t⟩,g⟩ := ((((f _ c).and (simultaneous l v p w)).and
      (feasible l v)).and (long.eventually (eventually_gt_atTop 0)) |>.and (eventually_gt_atTop 1)).exists
    have j := b fun z r => (y z.1 (scales z r)).le.trans (mul_le_mul_of_nonneg_right (k z r) t.le)
    rw [contents h.1 (Nat.zero_le _),stock,whole] at j
    exact j.not_ge (Nat.floor_le (mul_nonneg l (Moving.positive g).le))
  rintro ⟨z,k,b⟩ s t
  filter_upwards [individual t (p.trans_le (scales z k).1) b] with X h
  exact fun m => h (m z k)

theorem real_primes {E : Set (ℝ × ℝ)} {q : ℝ} (h : baseCheck (fun _ => degree) q)
    (f : forces E q 0) (g : arbitrarily fun X => meets E X degree) : Shared.Goal := by
  obtain ⟨n,b⟩ := eventually_atTop.mp (f _ ⟨real_supply,unchanged,h⟩)
  intro N
  obtain ⟨X,x,r⟩ := g (n+N)
  have v := b X (by omega) r
  change 0*forecast X < (countAt X 0:ℝ) at v
  rw [zero_mul,bin_zero] at v
  obtain ⟨p,u⟩ := card_pos.mp (Nat.cast_pos.mp v)
  obtain ⟨i,j⟩ := mem_filter.mp u
  obtain ⟨k,t⟩ := mem_filter.mp i
  exact ⟨p,(show N ≤ X by omega).trans_lt (mem_Ioc.mp k).1,t,j⟩

#print axioms individual
#print axioms best_single
#print axioms real_primes
end
end GapTwo.Multi
