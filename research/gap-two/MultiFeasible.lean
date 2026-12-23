import MultiExact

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

theorem necessary {s : ℕ → ℕ → ℕ} {a b : ℝ} (g : supply s) (p : 0 < a)
    (e : b < critical a 0) :
    ∀ᶠ X : ℕ in atTop, b*resolution X < observed X (s X) a := by
  have h : 2*b/a < allowance a 0 := (div_lt_iff₀ p).mpr
    (by unfold critical at e; linarith only [e])
  obtain ⟨k,c,l,r,v⟩ := usable p h
  filter_upwards [partners_table g p l r,v,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X w t j y
  have z := algebra p j (Moving.positive y) (T:=0) le_rfl (by simp) w t
  rw [zero_add] at z
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*Drift.scale X/a)
  rw [show 2*Drift.scale X/a*(b*resolution X)=2*b/a*forecast X by unfold resolution;field_simp]
  exact z

def consistent (E : Set (ℝ × ℝ)) (q : ℝ) :=
  ∃ s, checks s q ∧ arbitrarily fun X => meets E X (s X)

theorem viable {E : Set (ℝ × ℝ)} {q a₀ A : ℝ} (p : 0 < a₀) (w : a₀ ≤ A)
    (scales : ∀ z ∈ E, z.1 ∈ Set.Icc a₀ A) (g : 0 ≤ q) :
    consistent E q ↔ ∀ z ∈ E, critical z.1 0 ≤ z.2 := by
  constructor
  · rintro ⟨s,c,t⟩ z h
    by_contra! e
    obtain ⟨n,f⟩ := eventually_atTop.mp (necessary c.1 (p.trans_le (scales z h).1) e)
    obtain ⟨X,l,u⟩ := t n
    exact (f X l).not_ge (u z h)
  intro h
  have c : checks (tableAt q 0) q := by
    refine ⟨adjacent g le_rfl,similar g le_rfl,?_⟩
    simpa using two_base g le_rfl
  refine ⟨_,c,?_⟩
  intro N
  obtain ⟨X,⟨b,u⟩,x⟩ := (((simultaneous g le_rfl p w).and
    (long.eventually (eventually_gt_atTop 0))).and (eventually_ge_atTop N)).exists
  exact ⟨X,x,fun z r => (b z.1 (scales z r)).le.trans (mul_le_mul_of_nonneg_right (h z r) u.le)⟩

theorem single {E : Set (ℝ × ℝ)} {q a₀ A : ℝ} (p : 0 < a₀) (w : a₀ ≤ A)
    (scales : ∀ z ∈ E, z.1 ∈ Set.Icc a₀ A) (g : 0 ≤ q) :
    consistent E q ∧ forces E q 0 ↔
    (∀ z ∈ E, critical z.1 0 ≤ z.2) ∧ ∃ z ∈ E, z.2 < critical z.1 q := by
  rw [viable p w scales g,best_single p w scales le_rfl g,sub_zero]

#print axioms necessary
#print axioms viable
#print axioms single
end
end GapTwo.Multi
