import CrossExact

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

/-- The same two possible partners suffice at every target y. -/
def partner (k b i : Row) := if k.index=i.index then b else k

def leaders (R : Set Row) (k b : Row) :=
  k ∈ R ∧ b ∈ R ∧ ∀ i ∈ R, k.index ≤ i.index ∧ quota b k.m ≤ quota i k.m

theorem find {R : Set Row} (f : R.Finite) (q : R.Nonempty) :
    ∃ k b, leaders R k b := by
  obtain ⟨k,h,l⟩ := least f q Row.index
  obtain ⟨b,t,v⟩ := least f q (fun i => quota i k.m)
  exact ⟨k,b,h,t,fun i e => ⟨l i e,v i e⟩⟩

theorem partner_mem {R : Set Row} {k b : Row} (t : leaders R k b) (i : Row) :
    partner k b i ∈ R := by
  rw [partner]
  split
  · exact t.2.1
  exact t.1

theorem dominates {R : Set Row} {i k b j : Row} (t : leaders R k b) (p : ∀ i ∈ R, Row.positive i)
    (a : i∈R) (g : j∈R) : allowance i j ≤ allowance i (partner k b i) := by
  have u := (t.2.2 i a).1
  have v := (t.2.2 j g).1
  have w := (t.2.2 b t.2.1).1
  have e := lead_positive (p i a).1 i.m
  rw [partner]
  split
  next h =>
    have l := (t.2.2 j g).2
    rw [show k.m=i.m by unfold Row.m;rw [h]] at l
    rw [allowance,allowance,if_neg (by omega : ¬j.index < i.index),
      if_neg (by omega : ¬b.index < i.index),Paired.frontier,Paired.frontier]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_left l _) e.le)
  next h =>
    rw [allowance,allowance,if_pos (by omega : k.index < i.index)]
    split
    · exact le_rfl
    rw [Paired.coefficient,Paired.frontier]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_self _ (quota_bounds (p j g) i.m).1.le) e.le)

def margin (i j : Row) := allowance i j-i.deficit

theorem linear_rule {R : Set Row} {k b : Row} {y : ℝ} (f : R.Finite)
    (p : ∀ i ∈ R, Row.positive i) (t : leaders R k b) (l : 0 ≤ y) :
    requires R y ↔ ∃ i ∈ R, y < margin i (partner k b i) := by
  rw [exact_rule f ⟨_,t.1⟩ p l]
  constructor
  · rintro ⟨i,a,j,g,h⟩
    exact ⟨i,a,lt_sub_iff_add_lt.mpr (h.trans_le (dominates t p a g))⟩
  rintro ⟨i,a,h⟩
  exact ⟨i,a,_,partner_mem t i,lt_sub_iff_add_lt.mp h⟩

theorem fixed_pair {R : Set Row} (f : R.Finite) (q : R.Nonempty)
    (p : ∀ i ∈ R, Row.positive i) :
    ∃ i ∈ R, ∃ j ∈ R, ∀ y ≥ (0:ℝ), (requires R y ↔ y < margin i j) ∧
      (requires R y ↔ requires {i,j} y) := by
  obtain ⟨k,b,t⟩ := find f q
  obtain ⟨i,h,v⟩ := least f q (fun a => -margin a (partner k b a))
  have e := partner_mem t i
  refine ⟨i,h,_,e,?_⟩
  intro y l
  have s : requires R y ↔ y < margin i (partner k b i) := by
    rw [linear_rule f p t l]
    constructor
    · rintro ⟨a,u,w⟩
      exact w.trans_le (neg_le_neg_iff.mp (v a u))
    exact fun w => ⟨i,h,w⟩
  refine ⟨s,?_,fun w => (two_suffice f q p l).mpr ⟨i,h,_,e,w⟩⟩
  exact fun w => by_pair (by simp) (by simp) (p i h).1 (p _ e).1 (lt_sub_iff_add_lt.mp (s.mp w))

#print axioms find
#print axioms partner_mem
#print axioms dominates
#print axioms linear_rule
#print axioms fixed_pair
end
end GapTwo.Cross
