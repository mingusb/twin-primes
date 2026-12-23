import RangeTransfer
import TransferLimit

/-! From a lower bound for a population and a separate retention estimate
to the external conjecture. Neither analytic hypothesis is postulated.
For the population of Li and Liu (arXiv:2606.05224v2, (1.10), Theorem 1.2),
u = 3 and v = 4. The second input is the unresolved one. -/
namespace FactorRange
open Finset
noncomputable section

-- The power gap absorbs every fixed logarithmic loss.
theorem budget {X A D M u v h r : ℕ} (large : 2 ≤ X)
    (slack : r*(u+v) < h*v) (small : D^h ≤ X^r)
    (cap : M^(u+v) ≤ (X+2)^u) (fits : X ≤ A*(D*M)) :
    X ≤ A^(h*(u+v))*2^(u*h) := by
  let k := r*(u+v) + u*h
  have le : k+1 ≤ h*(u+v) := by
    unfold k
    rw [mul_add h, mul_comm h u]
    omega
  have pos : 0 < X := by omega
  have d : D^(h*(u+v)) ≤ X^(r*(u+v)) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left small _
  have f : M^(h*(u+v)) ≤ (2*X)^(u*h) := by
    rw [mul_comm h, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (cap.trans (Nat.pow_le_pow_left (by omega) _)) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos k)
  calc
    X * X^k = X^(k+1) := (pow_succ' ..).symm
    _ ≤ X^(h*(u+v)) := Nat.pow_le_pow_right pos le
    _ ≤ (A*(D*M))^(h*(u+v)) := Nat.pow_le_pow_left fits _
    _ ≤ A^(h*(u+v))*(X^(r*(u+v))*(2*X)^(u*h)) := by
      rw [mul_pow, mul_pow D M]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul d f)
    _ = _ := by unfold k; rw [pow_add, mul_pow]; ring

/-- A power-saving error suffices even if the passing fraction tends
to zero. The pool estimate and the survival estimate are distinct. -/
theorem retention {u v C m B h r : ℕ} (pos : 0 < u) (lt : u < v)
    (slack : r*(u+v) < h*v)
    (mass : ∀ X ≥ B, X ≤ C*(Nat.log 2 X)^m * (pool u v X).card)
    (often : ∀ b : ℕ, ∃ X ≥ b, ∃ D : ℕ, D^h ≤ X^r ∧
      (pool u v X).card ≤ D*(survivors u v X (bases u v X)).card) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinSpecification.unbounded.mpr
  intro K
  by_contra! no
  let H := h*(u+v)
  obtain ⟨b,hb⟩ := ShiftTransfer.poly_slack ((C*(K+15))^H*2^(u*h)) (m*H)
  obtain ⟨X,hX,D,small,save⟩ := often (max (max b B) (max 2 ((2^64)^(u+v))))
  obtain ⟨l,hi⟩ := max_le_iff.mp hX
  obtain ⟨hi1,hi2⟩ := max_le_iff.mp hi
  have cap : 2^64 ≤ root u v X := root_ge (by omega)
    (hi2.trans ((Nat.le_add_right X 2).trans (Nat.le_self_pow pos.ne' _)))
  have z : (twins X).card ≤ K := by
    have e : twins X ⊆ Icc 1 K := by
      intro p hp
      obtain ⟨w,a,t⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_Icc.mp w).1,le_of_not_gt fun gt => no p gt a t⟩
    simpa [Nat.card_Icc] using card_le_card e
  have hz : 64 ≤ height u v X := Nat.le_log_of_pow_le (by decide) cap
  have est := general (bs:=bases u v X) lt cap (a:=2) (by decide) (by omega) (by rfl)
  have surv : (survivors u v X (bases u v X)).card ≤ (K+15)*root u v X := by
    have kp : K ≤ K*root u v X := Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by positivity) cap)
    rw [add_mul]
    omega
  have fit : X ≤ (C*(K+15)*(Nat.log 2 X)^m)*(D*root u v X) := by
    apply (mass X (max_le_iff.mp l).2).trans
    apply (Nat.mul_le_mul_left _ (save.trans (Nat.mul_le_mul_left D surv))).trans
    exact le_of_eq (by ring)
  have limit := budget hi1 slack small (root_le (by omega)) fit
  apply (hb X (max_le_iff.mp l).1).not_ge
  apply limit.trans
  unfold H
  rw [mul_pow,← pow_mul]
  exact le_of_eq (by ring)

/-- In particular, a surviving fraction of one in floor(sqrt X)
on an unbounded sequence is enough for this published population. -/
theorem one_in_sqrt {C B : ℕ}
    (mass : ∀ X ≥ B, X ≤ C*(Nat.log 2 X)^2 * (pool 3 4 X).card)
    (often : ∀ b : ℕ, ∃ X ≥ b,
      (pool 3 4 X).card ≤ X.sqrt*(survivors 3 4 X (bases 3 4 X)).card) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply retention (by decide : 0 < 3) (by decide : 3 < 4)
    (by decide : 1*(3+4) < 2*4) mass
  intro b
  obtain ⟨X,h,t⟩ := often b
  exact ⟨X,h,X.sqrt,by simpa [sq] using Nat.sqrt_le X,t⟩

#print axioms retention
#print axioms one_in_sqrt
end
end FactorRange
