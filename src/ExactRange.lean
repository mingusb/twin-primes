import SmoothRange

/-! Two uses of a result about the number of smooth integers. The
population is precisely the form in Li and Liu, (1.10) with a = 1.75.
The paper's population lower bound is not used to establish exactness. -/
namespace FactorRange
open Finset ShiftTest.Facts Products Classical
noncomputable section

def bits (X : ℕ) := Nat.log 2 (X+2)+1
def exactBases (X : ℕ) := primeList ((32*bits X)^4)
def exactCount (X : ℕ) := (survivors 3 4 X (exactBases X)).card

theorem no_loss {X u v k J : ℕ} {bs : List ℕ} (lt : u < v)
    (hk : 6 ≤ k) (scale : (16*J)^v ≤ (2^(2*k))^(v-u))
    (full : Covers bs (2^(2*k))) (cap : X+2 ≤ 2^J) :
    survivors u v X bs = twins X := by
  apply Subset.antisymm _ (genuine ..)
  intro p hp
  obtain ⟨i,pa⟩ := mem_filter.mp hp
  obtain ⟨w,a,r,q,hr,hq,eq,s⟩ := mem_filter.mp i
  rcases hr with rfl|hr
  · rw [one_mul] at eq
    exact mem_filter.mpr ⟨w,a,eq ▸ hq⟩
  have h : q ≤ 2^J :=
    (Nat.le_mul_of_pos_left q hr.pos).trans (eq.le.trans
      ((Nat.add_le_add_right (mem_Icc.mp w).2 2).trans cap))
  exact False.elim (excludes lt hk scale full hr.one_lt hq s h (eq.symm ▸ pa))

theorem fourth_power {X : ℕ} {bs : List ℕ} (full : Covers bs ((32*bits X)^4)) :
    survivors 3 4 X bs = twins X := by
  let J := bits X
  let k := 2*(5+Nat.log 2 J)
  have jp : 0 < J := Nat.succ_pos _
  have width : 2^(2*k) = (2^(5+Nat.log 2 J))^4 := by
    unfold k
    rw [← pow_mul]
    congr 1
    ring
  have scale : (16*J)^4 ≤ (2^(2*k))^(4-3) := by
    rw [show 4-3=1 by decide,pow_one,width]
    apply Nat.pow_le_pow_left
    exact (Nat.mul_le_mul_left 16 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) J).le).trans_eq
      (by rw [pow_add 2 5, pow_succ 2]; ring)
  have size : 2^(2*k) ≤ (32*bits X)^4 := by
    rw [width,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 (Nat.pow_log_le_self 2 jp.ne')) _
  exact no_loss (by decide) (by unfold k; omega) scale
    (fun p hp le => full p hp (le.trans size)) (Nat.lt_pow_succ_log_self (by decide) (X+2)).le

theorem exact_count (X : ℕ) : exactCount X = (twins X).card :=
  congrArg Finset.card (fourth_power (primeList_covers _))

/-- A precise target for this list, with the quantifier over cutoffs
outside the search. A finite computation cannot supply this input. -/
theorem exact_criterion :
    PaperLib.Nat.TwinPrimeConjecture ↔ ∀ K : ℕ, ∃ X : ℕ, K < exactCount X := by
  rw [TwinSpecification.unbounded]
  simp_rw [exact_count]
  constructor
  · intro h K
    induction K with
    | zero =>
      obtain ⟨p,g,a,t⟩ := h 0
      exact ⟨p,card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨g,le_rfl⟩,a,t⟩⟩⟩
    | succ n ih =>
      obtain ⟨x,m⟩ := ih
      obtain ⟨p,g,a,t⟩ := h x
      have sub : twins x ⊂ twins p := by
        refine ⟨filter_subset_filter _ (Icc_subset_Icc le_rfl g.le), fun z => ?_⟩
        have hp := z (show p ∈ twins p from
          mem_filter.mpr ⟨mem_Icc.mpr ⟨a.pos,le_rfl⟩,a,t⟩)
        exact g.not_ge (mem_Icc.mp (mem_filter.mp hp).1).2
      exact ⟨p,lt_of_le_of_lt m (card_lt_card sub)⟩
  · intro unbounded K
    obtain ⟨x,h⟩ := unbounded K
    by_contra! no
    have sub : twins x ⊆ Icc 1 K := by
      intro p hp
      obtain ⟨w,a,t⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_Icc.mp w).1,le_of_not_gt fun gt => no p gt a t⟩
    exact h.not_ge (by simpa [Nat.card_Icc] using card_le_card sub)

#print axioms fourth_power
#print axioms exact_criterion
end
end FactorRange
