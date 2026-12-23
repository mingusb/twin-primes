module
public import FixedBox

@[expose] public section


/-! The larger prime factor can be above the square root of the size
limit. Doubling the auxiliary side length shrinks the allowable smaller
factor fast enough to pay for all the resulting boxes. -/
namespace ShiftTest.Facts.Fixed
open Finset Classical
noncomputable section
variable {k : ℕ} (A : Basis k)

def possible (N : ℕ) := (Icc 1 N).filter fun n =>
  ∃ q r : ℕ, 1 < q ∧ q < r ∧ r.Prime ∧ q*r = n ∧ period A r ∣ q-1

def far (L N D : ℕ) := (Icc 1 N).filter fun n =>
  ∃ q r : ℕ, 1 < q ∧ D^(k+1) < r ∧ 2^L ≤ r ∧ r.Prime ∧ q*r = n ∧ period A r ∣ q-1

theorem layer (L N D : ℕ) :
    (far A L N D).card ≤ (box A L (N/D^(k+1)) (D*2)).card +
      (far A L N (D*2)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  obtain ⟨i,q,r,hq,lo,large,hr,eq,dv⟩ := mem_filter.mp hn
  rcases le_or_gt r ((D*2)^(k+1)) with b|b
  · have h : q ≤ N/D^(k+1) := by
      by_cases z : D = 0
      · subst D
        rw [zero_mul,zero_pow (by omega : k+1 ≠ 0)] at b
        exact False.elim (hr.pos.not_ge b)
      rw [Nat.le_div_iff_mul_le (by positivity)]
      exact (Nat.mul_le_mul_left _ lo.le).trans (eq.le.trans (mem_Icc.mp i).2)
    rw [← eq]
    exact mem_union_left _ (box_mem A hr large b hq h dv)
  exact mem_union_right _ (mem_filter.mpr ⟨i,q,r,hq,b,large,hr,eq,dv⟩)

/-- t and s clear the denominator in the tail estimate. Every layer
spends 2t. The remaining s pays the doubled box from the next layer. -/
theorem tail {t s : ℕ} (ratio : 2*t+s ≤ s*2^k) (L N : ℕ) {D : ℕ} (pos : 0 < D) :
    D^k * (t*(L*(far A L N D).card)) ≤ (2*t+s)*boxCost A*N := by
  suffices h : ∀ f d : ℕ, N ≤ (d*2^f)^(k+1) →
      d^k * (t*(L*(far A L N d).card)) ≤ (2*t+s)*boxCost A*N by
    apply h N D
    have v := Nat.le_mul_of_pos_left (2^N) pos
    exact Nat.lt_two_pow_self.le.trans
      (v.trans (Nat.le_self_pow (by omega : k+1 ≠ 0) _))
  intro f
  induction f with
  | zero =>
    intro d lim
    rw [pow_zero,mul_one] at lim
    have e : far A L N d = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨w,q,r,hq,h,_,_,eq,_⟩ := mem_filter.mp hn
      have u := (mem_Icc.mp w).2
      have := Nat.le_mul_of_pos_left r (by omega : 0 < q)
      omega
    simp [e]
  | succ f ih =>
    intro d lim
    have top : N ≤ (d*2*2^f)^(k+1) := by
      rw [mul_assoc, mul_comm 2 (2^f), ← pow_succ]
      exact lim
    have rest : d^k * (t*(L*(far A L N (d*2)).card)) ≤ s*boxCost A*N := by
      have h := ih (d*2) top
      rw [mul_pow] at h
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
      rw [← mul_assoc (2^k),mul_comm (2^k) (d^k)]
      apply h.trans
      exact (Nat.mul_le_mul_right N (Nat.mul_le_mul_right _ ratio)).trans_eq (by ring)
    have first := box_card A L (N/d^(k+1)) (d*2)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left t (Nat.mul_le_mul_left L
      (layer A L N d)))).trans
    rw [mul_add,mul_add,mul_add]
    apply (Nat.add_le_add (Nat.mul_le_mul_left (d^k) (Nat.mul_le_mul_left t first)) rest).trans
    have u := Nat.mul_le_mul_left (2*t*boxCost A) (Nat.mul_div_le N (d^(k+1)))
    set W := N / d^(k+1)
    rw [pow_succ d k] at u
    linarith only [u]

theorem far_bound (hk : 0 < k) (L N j : ℕ) :
    (2^j)^k * (L*(far A L N (2^j)).card) ≤ 4*boxCost A*N := by
  have z : 2 ≤ 2^k := Nat.one_lt_pow hk.ne' (by decide)
  simpa using tail A (s:=2) (t:=1) (by omega) L N (by positivity : 0 < 2^j)


def totalCost := 1+5*boxCost A

/-- The quantitative form. Set D=2^j and assume N ≤ D^(2k+2).
Multiplication by j retains an explicit logarithmic saving. -/
theorem power_bound {N j : ℕ} (hk : 0 < k) (_hj : 0 < j)
    (cover : N ≤ (2^j)^(2*k+2)) :
    j * (possible A N).card ≤ totalCost A * (2^j)^(k+2) := by
  let D := 2^j
  have sub : possible A N ⊆ Icc 1 (D^2) ∪
      (box A j (D^(k+1)) D ∪ far A j N D) := by
    intro n hn
    obtain ⟨w,q,r,hq,lt,hr,eq,dv⟩ := mem_filter.mp hn
    rcases lt_or_ge r D with lo|lo
    · apply mem_union_left
      exact mem_Icc.mpr ⟨(mem_Icc.mp w).1,eq.symm.le.trans (by
        rw [sq]; exact Nat.mul_le_mul (lt.trans lo).le lo.le)⟩
    apply mem_union_right
    rcases le_or_gt r (D^(k+1)) with a|a
    · rw [← eq]
      exact mem_union_left _ (box_mem A hr lo a hq (lt.le.trans a) dv)
    exact mem_union_right _ (mem_filter.mpr ⟨w,q,r,hq,a,lo,hr,eq,dv⟩)
  have cnt := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_union_le _ _) _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at cnt
  have small : j*D^2 ≤ D^(k+2) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self.le.trans (Nat.le_self_pow hk.ne' _))
  have middle : j*(box A j (D^(k+1)) D).card ≤ boxCost A*D^(k+2) := by
    apply (box_card A j (D^(k+1)) (2^j)).trans_eq
    change boxCost A*D*D^(k+1) = _
    rw [pow_succ D (k+1)]
    ring
  have last : j*(far A j N D).card ≤ 4*boxCost A*D^(k+2) := by
    apply Nat.le_of_mul_le_mul_left _ (by unfold D; positivity : 0 < D^k)
    apply (far_bound A hk j N j).trans
    apply (Nat.mul_le_mul_left (4*boxCost A) cover).trans_eq
    change 4*boxCost A*D^(2*k+2) = _
    rw [show 2*k+2=k+(k+2) by omega,pow_add D k (k+2)]
    ring
  apply (Nat.mul_le_mul_left j cnt).trans
  rw [mul_add,mul_add]
  exact (Nat.add_le_add small (Nat.add_le_add middle last)).trans_eq
    (by unfold totalCost D; ring)

#print axioms far_bound
#print axioms power_bound
end
end ShiftTest.Facts.Fixed
