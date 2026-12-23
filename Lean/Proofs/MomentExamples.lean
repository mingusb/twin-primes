module
public import TunedFermat

@[expose] public section


/-! Certificate rows from moments.py. The first exponent is maximal
under the former room condition. The new exponent is feasible. -/
namespace SingleBase.Tuned
open ShiftTest SieveKit ShiftTransfer

structure Pick (j e a m u gain : ℕ) : Prop where
  former : e+3*e*e ≤ j
  stops : j < (e+1)+3*(e+1)*(e+1)
  room : a+3*a*m ≤ j
  price : 2^a*(j+1)^u ≤ (j+1)*(u+1)^(m+1)
  rise : a = e+gain

theorem Pick.compare {j e a m u g X : ℕ} (p : Pick j e a m u g)
    (size : 2*X+2 = 2^j) (hx : 3 ≤ X) {s : Screen} (test : usesTwo s) :
    (∀ z, 2^(z+3*z*z) ≤ 2*X+2 → z ≤ e) ∧
    2^g*(2^e*(pairCount X s - T X)) ≤ (4*j+8)*(2*X+2) := by
  constructor
  · intro z h
    rw [size] at h
    have fine := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    by_contra! more
    have le := Nat.mul_le_mul (show 3*(e+1) ≤ 3*z by omega) more
    exact p.stops.not_ge ((Nat.add_le_add more le).trans fine)
  · rw [← mul_assoc,←pow_add,add_comm g,←p.rise]
    have t : Ticket (2*X+2) j a m u :=
      ⟨(Nat.pow_le_pow_right (by decide) p.room).trans_eq size.symm,size.le,p.price⟩
    exact (pair test hx t).2

set_option exponentiation.threshold 8192

theorem sample256 : Pick 256 9 9 9 1 0 := by
  constructor <;> decide

theorem sample1024 : Pick 1024 18 18 18 2 0 := by
  constructor <;> decide

theorem sample2048 : Pick 2048 25 28 24 2 3 := by
  constructor <;> decide

theorem sample4096 : Pick 4096 36 41 32 3 5 := by
  constructor <;> decide

theorem sample16384 : Pick 16384 73 93 58 5 20 := by
  constructor <;> decide

theorem sample65536 : Pick 65536 147 213 102 8 66 := by
  constructor <;> decide

theorem sample262144 : Pick 262144 295 479 182 14 184 := by
  constructor <;> decide

theorem sample1048576 : Pick 1048576 591 1064 328 23 473 := by
  constructor <;> decide

#print axioms Pick.compare
#print axioms sample4096
#print axioms sample1048576
end SingleBase.Tuned
