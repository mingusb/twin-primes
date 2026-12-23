import CrossThreshold

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

open GapTwo.Multi

theorem witness {R : Set Row} {y : ℝ} (f : R.Finite) (q : R.Nonempty)
    (u : ∀ i ∈ R, Row.positive i) (p : 0 ≤ y) (h : ¬certificate R y) :
    ∃ s, checks s 0.343248 ∧ ∀ᶠ X : ℕ in atTop, passes R X (s X) ∧
      (bin X (s X) 0:ℝ) ≤ y*resolution X := by
  obtain ⟨P,k,b,t,v,e,r,l,a⟩ := configure f q u p
  have w : ∀ᶠ X : ℕ in atTop, passes R X (P.tableAt X) := by
    apply (eventually_all_finite f).mpr
    intro i j
    obtain ⟨m,n,c⟩ := a i j
    have d : P.m ≤ i.m := by rw [r];unfold Row.m;omega
    apply P.accepts (u i j) d (r ▸ n : P.z ≤ quota i P.m) c
    rw [e]
    rcases P.from_pair r l m (a b v).1 with g|g
    · rw [g]
      exact le_of_not_gt fun z => h ⟨i,j,k,t,z⟩
    rw [g]
    exact le_of_not_gt fun z => h ⟨i,j,b,v,z⟩
  refine ⟨_,P.accepted,?_⟩
  filter_upwards [w,P.zero_count] with X H J
  rw [←e]
  exact ⟨H,J.1⟩

theorem exact_rule {R : Set Row} {y : ℝ} (f : R.Finite) (q : R.Nonempty)
    (u : ∀ i ∈ R, Row.positive i) (p : 0 ≤ y) :
    requires R y ↔ certificate R y := by
  refine ⟨?_,sufficient u⟩
  intro g
  by_contra h
  obtain ⟨s,t,l⟩ := witness f q u p h
  obtain ⟨X,⟨v,e⟩,j⟩ := (l.and (g s t)).exists
  exact (not_lt.mpr e) (j v)

theorem two_suffice {R : Set Row} {y : ℝ} (f : R.Finite) (q : R.Nonempty)
    (u : ∀ i ∈ R, Row.positive i) (p : 0 ≤ y) :
    requires R y ↔ ∃ i ∈ R, ∃ j ∈ R, requires {i,j} y := by
  constructor
  · intro h
    obtain ⟨i,v,j,e,t⟩ := (exact_rule f q u p).mp h
    exact ⟨i,v,j,e,by_pair (by simp : i ∈ ({i,j} : Set Row)) (by simp) (u i v).1 (u j e).1 t⟩
  rintro ⟨i,v,j,e,t⟩ s g
  filter_upwards [t s g] with X a
  intro l
  apply a
  intro k r
  rcases Set.mem_insert_iff.mp r with z|z
  · exact l k (z.symm ▸ v)
  rw [Set.mem_singleton_iff] at z
  exact l k (z.symm ▸ e)

theorem real_count {R : Set Row} {y : ℝ} (g : requires R y) :
    ∀ᶠ X : ℕ in atTop, passes R X degree → y*resolution X < (Soft.twins X).card := by
  filter_upwards [g _ ⟨real_supply,unchanged,actual_base⟩] with X e
  exact fun h => (e h).trans_eq (by exact_mod_cast bin_zero X)

theorem real_goal {R : Set Row} (g : requires R 0)
    (h : arbitrarily fun X => passes R X degree) : Shared.Goal := by
  obtain ⟨m,f⟩ := eventually_atTop.mp (real_count g)
  intro N
  obtain ⟨X,x,q⟩ := h (m+N)
  have u := f X (by omega) q
  rw [zero_mul] at u
  obtain ⟨w,s⟩ := card_pos.mp (Nat.cast_pos.mp u)
  obtain ⟨i,j⟩ := mem_filter.mp s
  obtain ⟨k,l⟩ := mem_filter.mp i
  exact ⟨w,(show N ≤ X by omega).trans_lt (mem_Ioc.mp k).1,l,j⟩

#print axioms witness
#print axioms exact_rule
#print axioms two_suffice
#print axioms real_count
#print axioms real_goal
end
end GapTwo.Cross
