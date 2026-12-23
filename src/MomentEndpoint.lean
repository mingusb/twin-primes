import TunedFermat

/-! A closed threshold for joint survival. The support count is the
missing input. The logarithms and square root here are rounded down. -/
namespace SingleBase.Tuned
open ShiftTransfer ShiftTest SieveKit SieveFusion
noncomputable section

def dropBits (L : ℕ) := Nat.sqrt (L * Nat.log 2 L / 16)
def depth (X : ℕ) := dropBits (Nat.log 2 (2*X+2))

theorem geometric {t : ℕ} (ht : 16 ≤ t) : 1024*(3*t+2) ≤ 2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ]
    omega

theorem goes_far {L : ℕ} (large : 48 ≤ Nat.log 2 L) :
    8*(Nat.log 2 L)*2^(Nat.log 2 L / 3) ≤ dropBits L := by
  let h := Nat.log 2 L
  let t := h/3
  change 8*h*2^t ≤ Nat.sqrt (L*h/16)
  have ok : 48 ≤ h := large
  have big : 1024*h ≤ 2^t := (show 1024*h ≤ 1024*(3*t+2) by unfold t;omega).trans
    (geometric (by unfold t;omega))
  have nz : L ≠ 0 := by intro z;simp [z] at large
  have l : (2^t)^3 ≤ L := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (show t*3 ≤ h by unfold t;omega)).trans
      (Nat.pow_log_le_self 2 nz)
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide : 0 < 16)]
  calc
    _ = 1024*h * (2^t)^2 * h := by ring
    _ ≤ 2^t * (2^t)^2 * h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big)
    _ ≤ _ := Nat.mul_le_mul_right _ ((pow_succ' _ 2).symm.le.trans l)

theorem room_bits {L h d : ℕ} (lh : 48 ≤ h) (ld : 8*h ≤ d) (cost : d*d ≤ L*h/16) :
    (d+h+6)+3*(d+h+6)*(4*d/h) ≤ L := by
  have lo : 5*(d+h+6) ≤ 6*d := by omega
  have up : h*(1+3*(4*d/h)) ≤ 13*d := by
    have := Nat.mul_div_le (4*d) h
    nlinarith
  have p := Nat.mul_le_mul lo up
  have q := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp cost
  apply Nat.le_of_mul_le_mul_right _ (show 0 < h by omega)
  nlinarith only [p,q,sq_nonneg (d:ℤ)]

theorem cost_bits {h d : ℕ} (lh : 48 ≤ h) (ld : 8*h*2^(h/3) ≤ d) :
    d+h+6+(h+2)*(2^(h/3)-1) ≤ (h/3)*(4*d/h+1) := by
  let t := h/3
  have ht : 5*h ≤ 16*t := by unfold t; omega
  have hp : 1 ≤ 2^t := Nat.two_pow_pos _
  have cap : 4*(d+h+6+(h+2)*(2^t-1)) ≤ 5*d := by
    have paid : 8*h*2^t ≤ d := ld
    have eq : (h+2)*(2^t-1) + (h+2) = (h+2)*2^t := by
      rw [Nat.mul_sub_left_distrib,mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp)]
    have big : 6*2^t ≤ h*2^t := Nat.mul_le_mul_right _ (by omega)
    nlinarith only [eq,big,paid,hp]
  have extra : 4*d ≤ h*(4*d/h+1) := by
    have := Nat.mod_add_div (4*d) h
    have lt := Nat.mod_lt (4*d) (show 0 < h by omega)
    rw [mul_add,mul_one]
    omega
  have b := Nat.mul_le_mul ht extra
  apply Nat.le_of_mul_le_mul_right _ (show 0 < h by omega)
  change (d+h+6+(h+2)*(2^t-1))*h ≤ t*(4*d/h+1)*h
  nlinarith only [b,Nat.mul_le_mul_right h cap]

theorem automatic {N : ℕ} (enough : 48 ≤ Nat.log 2 (Nat.log 2 N)) :
    let L := Nat.log 2 N
    let h := Nat.log 2 L
    Ticket N (L+1) (dropBits L+h+6) (4*dropBits L/h) (2^(h/3)-1) := by
  intro L h
  have w : 8*h*2^(h/3) ≤ dropBits L := goes_far enough
  have nz : N ≠ 0 := by intro z;simp [z] at enough
  have cap : L+2 ≤ 2^(h+2) := by
    have t : L < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) L
    rw [show h+2=h+1+1 by rfl, pow_succ]
    omega
  refine ⟨?_,(Nat.lt_pow_succ_log_self (by decide) N).le,?_⟩
  · apply le_trans _ (Nat.pow_log_le_self 2 nz)
    apply Nat.pow_le_pow_right (by decide)
    exact room_bits (h:=h) (L:=L) enough ((Nat.le_mul_of_pos_right _
      (Nat.two_pow_pos _)).trans w) (Nat.sqrt_le _)
  · apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)).trans
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega))
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel (Nat.two_pow_pos _),← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (cost_bits enough w)

#print axioms automatic
end
end SingleBase.Tuned
