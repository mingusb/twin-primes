import TunedFermat

/-! An effective calibration. The new exponent eventually beats every
fixed multiple of every exponent admitted by the earlier room condition.
All comparisons concern error *allowances*, never observed error counts. -/
namespace SingleBase.Tuned
open ShiftTransfer ShiftTest SieveKit
noncomputable section

def cells (h : ℕ) := 2^(2*h)
def exponent (h : ℕ) := h*cells h
def edge (h : ℕ) := 7*h*(cells h)^2
def scale (N : ℕ) :=
  Nat.findGreatest (fun h => edge h ≤ Nat.log 2 N) (Nat.log 2 N)

theorem cells_step (h : ℕ) : cells (h+1) = 4*cells h := by
  unfold cells
  rw [Nat.mul_succ, pow_add, mul_comm]
  rfl

theorem edge_ge (h : ℕ) : h ≤ edge h := by
  have hp : 1 ≤ cells h := Nat.two_pow_pos _
  unfold edge
  exact (show h ≤ 7*h by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem edge_le (h : ℕ) : edge h + 1 ≤ 2^(8*h) := by
  have low : 7*h+1 ≤ 2^(4*h) := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [Nat.mul_succ 4,pow_add]
      omega
  have pos : 1 ≤ 2^(4*h) := Nat.two_pow_pos _
  unfold edge cells
  rw [← pow_mul,show 2*h*2=4*h by omega,show 8*h=4*h+4*h by omega,pow_add]
  exact (show 7*h*2^(4*h)+1 ≤ (7*h+1)*2^(4*h) by rw [add_mul,one_mul];omega).trans
    (Nat.mul_le_mul_right _ low)

theorem bracket {N t : ℕ} (lo : edge t ≤ Nat.log 2 N) :
    t ≤ scale N ∧ edge (scale N) ≤ Nat.log 2 N ∧ Nat.log 2 N < edge (scale N+1) := by
  have l := (edge_ge t).trans lo
  refine ⟨Nat.le_findGreatest l lo, Nat.findGreatest_spec (P:=fun k => edge k ≤ Nat.log 2 N) l lo, ?_⟩
  by_contra! more
  have z : scale N+1 ≤ scale N := Nat.le_findGreatest ((edge_ge _).trans more) more
  omega

theorem width {h j : ℕ} (large : 4 ≤ h) (hi : j < edge (h+1)) :
    (j+1)+1 ≤ 2^(10*h) := by
  apply le_trans _ ((edge_le _).trans
    (Nat.pow_le_pow_right (by decide) (show 8*(h+1) ≤ 10*h by omega)))
  omega

theorem calibrate {N h : ℕ} (large : 4 ≤ h) (lo : edge h ≤ Nat.log 2 N)
    (hi : Nat.log 2 N < edge (h+1)) :
    Ticket N (Nat.log 2 N+1) (exponent h) (2*cells h) (2^h-1) := by
  have hn : N ≠ 0 := by
    intro z
    have := (edge_ge h).trans lo
    simp [z] at this
    omega
  refine ⟨?_,(Nat.lt_pow_succ_log_self (by decide) N).le,?_⟩
  · apply le_trans _ (Nat.pow_log_le_self 2 hn)
    refine Nat.pow_le_pow_right (by decide) (le_trans ?_ lo)
    have pos := show 1 ≤ cells h from Nat.two_pow_pos _
    have up : h*cells h ≤ (h*cells h)*cells h := Nat.le_mul_of_pos_right _ pos
    unfold exponent edge
    nlinarith
  · have hp : 10 ≤ 2^h := le_trans (show 10 ≤ 2^4 by decide)
      (Nat.pow_le_pow_right (by decide) large)
    have small : 10*h*(2^h-1) ≤ exponent h := by
      calc
        _ ≤ 10*h*2^h := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ 2^h*h*2^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
        _ = _ := by unfold exponent cells; rw [two_mul,pow_add];ring
    have aux : (Nat.log 2 N+1+1)^(2^h-1) ≤ 2^(exponent h) := by
      apply (Nat.pow_le_pow_left (width large hi) _).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) small
    apply (Nat.mul_le_mul_left _ aux).trans
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega))
    rw [← pow_add,Nat.sub_add_cancel (Nat.two_pow_pos h),← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold exponent
    nlinarith

theorem squared {h j : ℕ} (pos : 0 < h) (hi : j < edge (h+1)) :
    j < 224*h*(cells h)^2 := by
  refine hi.trans_le ?_
  unfold edge
  rw [cells_step,mul_pow]
  calc
    _ = 112*(h+1)*(cells h)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- An integer-only version of the square-root log-log gain. -/
theorem gain {N : ℕ} (large : edge 4 ≤ Nat.log 2 N) :
    Nat.log 2 N * Nat.log 2 (Nat.log 2 N) ≤ 2240*(exponent (scale N))^2 := by
  obtain ⟨l,h,g⟩ := bracket large
  have ht := width l g
  have le := (edge_ge 4).trans large
  have small : Nat.log 2 (Nat.log 2 N) < 10*scale N :=
    Nat.log_lt_of_lt_pow (by omega) (by omega)
  exact (Nat.mul_le_mul (squared (by omega) g).le small.le).trans_eq (by unfold exponent;ring)

/-- Compare at the same N and the same upper bit count j. -/
theorem arbitrarily_better (R : ℕ) :
    ∃ K, ∀ N ≥ K, ∃ a m u, Ticket N (Nat.log 2 N+1) a m u ∧
      ∀ e, 2^(e+3*e*e) ≤ N → R*e < a := by
  let t := 4+80*R^2
  refine ⟨2^(edge t), fun N hn => ?_⟩
  have step := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  obtain ⟨l,h,g⟩ := bracket step
  have big : 4 ≤ scale N := le_trans (show 4 ≤ t by unfold t;omega) l
  refine ⟨_,_,_,calibrate big h g, fun e he => ?_⟩
  have cap := (Nat.le_log_of_pow_le (by decide : 1 < 2) he).trans_lt (squared (by omega) g)
  have strict : 224*R^2 < 3*scale N := by unfold t at l; omega
  have cp : 0 < scale N*(cells (scale N))^2 := by unfold cells; positivity
  have z : 3*(R*e)^2 < 3*(exponent (scale N))^2 := by
    calc
      _ ≤ R^2*(224*scale N*(cells (scale N))^2) := by
        rw [mul_pow,← mul_assoc,mul_comm 3, mul_assoc]
        exact Nat.mul_le_mul_left _ (by nlinarith)
      _ = (224*R^2)*(scale N*(cells (scale N))^2) := by ring
      _ < _ := (Nat.mul_lt_mul_of_pos_right strict cp).trans_eq (by unfold exponent;ring)
  exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)

#print axioms calibrate
#print axioms gain
#print axioms arbitrarily_better
end
end SingleBase.Tuned
