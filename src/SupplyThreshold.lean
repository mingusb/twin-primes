import MomentEndpoint

/-! The first input to 'from_survivors' is about the joint count only.
No estimate for the number of false positives is requested from the user. -/
namespace SingleBase.Tuned
open ShiftTransfer ShiftTest SieveKit SieveFusion
noncomputable section

theorem margin {X : ℕ} (hx : 3 ≤ X) (L : ℕ) :
    (4*(L+1)+8)*(2*X+2) < 2^(Nat.log 2 L+6)*X := by
  let h := Nat.log 2 L
  have w : L < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  have pos := Nat.two_pow_pos h
  rw [pow_succ] at w
  change _ < 2^(h+6)*X
  rw [pow_add]
  have e : L+3 ≤ 4*2^h := by omega
  have l := Nat.mul_le_mul e (show 2*X+2 ≤ 3*X by omega)
  have p : 0 < 2^h*X := Nat.mul_pos pos (by omega)
  nlinarith only [l,p]

theorem rate {X : ℕ} {s : Screen} (hx : 3 ≤ X)
    (huge : 48 ≤ Nat.log 2 (Nat.log 2 (2*X+2))) (test : usesTwo s) :
    2^(depth X)*(pairCount X s - T X) < X := by
  let L := Nat.log 2 (2*X+2)
  have r := (pair test hx (automatic huge)).2.trans_lt (margin hx L)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(Nat.log 2 L + 6))
  rw [← mul_assoc,←pow_add, show Nat.log 2 L + 6 + depth X =
    dropBits L + Nat.log 2 L + 6 by unfold depth L;omega]
  exact r

theorem positive {X : ℕ} {s : Screen} (hx : 3 ≤ X)
    (huge : 48 ≤ Nat.log 2 (Nat.log 2 (2*X+2))) (test : usesTwo s)
    (supplied : X ≤ 2^(depth X)*pairCount X s) : 0 < T X := by
  by_contra! no
  have h := rate hx huge test
  rw [Nat.eq_zero_of_le_zero no,Nat.sub_zero] at h
  exact supplied.not_gt h

private theorem by_threshold (k : ℕ) (hk : 48 ≤ k) (survive : ∀ b : ℕ, ∃ X > b,
    X ≤ 2^(depth X)*pairCount X (fermat 2)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro b
  obtain ⟨X,w,s⟩ := survive (max b (max 3 (2^(2^k:ℕ))))
  obtain ⟨l,h⟩ := max_lt_iff.mp w
  obtain ⟨big,cap⟩ := max_lt_iff.mp h
  have huge := hk.trans (Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_log_of_pow_le
    (by decide : 1 < 2) (cap.le.trans (show X ≤ 2*X+2 by omega))))
  exact ⟨X,l,(TwinClosure.gap_iff X).mpr (positive big.le huge just_two s)⟩

theorem from_survivors (survive : ∀ b : ℕ, ∃ X > b,
    X ≤ 2^(depth X)*pairCount X (fermat 2)) :
    PaperLib.Nat.TwinPrimeConjecture :=
  by_threshold 48 le_rfl survive

#print axioms rate
#print axioms from_survivors
end
end SingleBase.Tuned
