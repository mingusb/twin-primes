module
public import FactFermat

@[expose] public section


/-! Two unconditional counting estimates. Each composite that survives
the first two tests has to occur in at least one of the two finite sets. -/
namespace ShiftTest.Facts
open Finset
noncomputable section

def small (b : ℕ) := (Icc 1 b).biUnion fun d =>
  ((factorsAt d ×ˢ factorsAt d).image fun z => z.1*z.2-2)

theorem small_card (b : ℕ) : (small b).card ≤ b^3 := by
  unfold small
  apply (card_biUnion_le_card_mul (n:=b*b) _ _ ?_).trans
  · simp [Nat.card_Icc,pow_succ, mul_assoc]
  · intro d hd
    apply card_image_le.trans
    rw [card_product]
    have u := (factor_budget d).trans (mem_Icc.mp hd).2
    exact Nat.mul_le_mul u u

def cells (m d : ℕ) := ((Icc 1 (m/d) ×ˢ Icc 1 (m/d)).image
  fun v => (1+d*v.1)*(1+d*v.2)-2)

def tail (m d k : ℕ) := (Icc (d+1) (d+k)).biUnion (cells m)

theorem cell_card (m d : ℕ) : d^2 * (cells m d).card ≤ m*m := by
  have l : (cells m d).card ≤ m/d*(m/d) := by
    unfold cells
    apply card_image_le.trans
    simp [card_product,Nat.card_Icc]
  apply (Nat.mul_le_mul_left _ l).trans
  rw [show d^2*(m/d*(m/d)) = (d*(m/d)) * (d*(m/d)) by ring]
  exact Nat.mul_le_mul (Nat.mul_div_le ..) (Nat.mul_div_le ..)

theorem tail_card (m d k : ℕ) : d*(tail m d k).card ≤ m*m := by
  induction k generalizing d with
  | zero => simp [tail]
  | succ k ih =>
    have inc : tail m d (k+1) ⊆ cells m (d+1) ∪ tail m (d+1) k := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      rw [mem_Icc] at ha
      by_cases e : a = d+1
      · subst a
        exact mem_union_left _ hx
      · exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_Icc.mpr (by omega),hx⟩)
    have cnt := (card_le_card inc).trans (card_union_le _ _)
    have h := ih (d+1)
    have c := cell_card m (d+1)
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
    linarith only [Nat.mul_le_mul_left ((d+1)*d) cnt, Nat.mul_le_mul_left d h,c,
      Nat.zero_le ((d+1)*(cells m (d+1)).card)]

def exceptional (b : ℕ) := small b ∪ tail (b^2) b (b^2)

theorem exception_bound {b : ℕ} (hb : 0 < b) : (exceptional b).card ≤ 2*b^3 := by
  apply (card_union_le _ _).trans
  have t : (tail (b^2) b (b^2)).card ≤ b^3 := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [show b*b^3 = b^2*b^2 by ring]
    exact tail_card .. 
  linarith only [t,small_card b]

#print axioms exception_bound
end
end ShiftTest.Facts
