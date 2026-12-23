module
public import FactFailureBound

@[expose] public section


/-! For d above a free threshold, bound all ordered factor pairs by
a dyadic cover of u*v ≤ N/d². No smoothness hypotheses enter. -/
namespace ShiftTest.Facts
open Finset
noncomputable section

def boxes (m K : ℕ) := (range K).biUnion fun j =>
  Ico (2^j) (2^(j+1)) ×ˢ Icc 1 (m/(2^j))

theorem boxes_card (m K : ℕ) : (boxes m K).card ≤ K*m := by
  unfold boxes
  apply (card_biUnion_le_card_mul _ _ m ?_).trans
  · rw [card_range]
  intro j _
  rw [card_product,Nat.card_Ico,Nat.card_Icc,pow_succ,
    show 2^j*2-2^j = 2^j by omega,Nat.add_sub_cancel]
  exact Nat.mul_div_le .. 

theorem in_boxes {u v m K : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : u*v ≤ m) (s : u < 2^K) : (u,v) ∈ boxes m K := by
  let j := Nat.log 2 u
  have lo : 2^j ≤ u := Nat.pow_log_le_self _ hu.ne'
  have hi : u < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  have sm : j < K := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hu.ne').mpr s
  refine mem_biUnion.mpr ⟨j,mem_range.mpr sm,mem_product.mpr
    ⟨mem_Ico.mpr ⟨lo,hi⟩,mem_Icc.mpr ⟨hv,?_⟩⟩⟩
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right v lo).trans h

def byGcd (N K d : ℕ) := (boxes (N/d^2) K).image
  fun t => (1+d*t.1)*(1+d*t.2)

def beyond (N K D len : ℕ) := (Icc (D+1) (D+len)).biUnion (byGcd N K)

theorem box_budget (N K d : ℕ) : d^2 * (byGcd N K d).card ≤ K*N := by
  apply (Nat.mul_le_mul_left _ (card_image_le.trans (boxes_card _ _))).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left K (Nat.mul_div_le ..)

theorem tail_budget (N K D len : ℕ) : D*(beyond N K D len).card ≤ K*N := by
  induction len generalizing D with
  | zero => simp [beyond]
  | succ len ih =>
    have inc : beyond N K D (len+1) ⊆ byGcd N K (D+1) ∪ beyond N K (D+1) len := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      rw [mem_Icc] at ha
      by_cases e : a = D+1
      · subst a
        exact mem_union_left _ hx
      · exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_Icc.mpr (by omega),hx⟩)
    have cnt := (card_le_card inc).trans (card_union_le _ _)
    have h := ih (D+1)
    have c := box_budget N K (D+1)
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos D)
    linarith only [Nat.mul_le_mul_left ((D+1)*D) cnt, Nat.mul_le_mul_left D h,c,
      Nat.zero_le ((D+1)*(byGcd N K (D+1)).card)]

#print axioms in_boxes
#print axioms tail_budget
end
end ShiftTest.Facts
