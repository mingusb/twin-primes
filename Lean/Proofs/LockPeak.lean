module
public import LockBudget

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

variable {A B C D : Finset ℕ} {j : Z} {N U T h k : ℕ}

theorem reverse_fee (b : B.card=78) (a : ∀ i, mass D i ≤ U)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r) (p : h ≤ mass B j)
    (num : 78*U + h*k < h*U+N+h)
    (i : Z) (d : i ≠ -j) : k ≤ mass D i := by
  have e := Nat.mul_le_mul_right (U-mass D i) p
  have t := one_fee b a v j i d
  by_contra! bad
  have q := Nat.mul_le_mul_left h (show mass D i + 1 ≤ k by omega)
  rw [Nat.mul_add,mul_one] at q
  rw [Nat.mul_sub] at e
  have bound := Nat.mul_le_mul_left h (a i)
  omega

theorem peak28 (b : B.card=78) (a : ∀ i, mass D i ≤ 1320)
    (v : ∀ r, r ≠ 0 → 71428 ≤ ways B D r) (t : D.card = 5596)
    (m : ∀ i, mass B i ≤ mass B j) : 28 ≤ mass B j := by
  have q : 27 ≤ mass B j := by
    by_contra! bad
    have k := sum_fee b a v t (k:=26) (h:=0) (j:=j) (by omega) (fun i _ => (m i).trans (by omega))
    omega
  by_contra! l
  have u := reverse_fee b a v q (k:=153) (by decide)
  have p := deposit b u
  have g := (budget b v).1
  rw [show mass B j=27 by omega] at p
  have i : mass D (-j) ≤ 4 := by omega
  have s : ∀ r, r ≠ j → mass B r ≤ 25 := by
    intro r e
    have w := one_fee b a v r (-j) (by simpa using e.symm)
    have e' := Nat.mul_le_mul_left (mass B r) (show 1316 ≤ 1320-mass D (-j) by omega)
    omega
  have f := sum_fee b a v t (h:=2) (j:=j) (by omega) s
  omega

theorem peak69 (b : B.card=78) (a : ∀ i, mass D i ≤ 1320)
    (v : ∀ r, r ≠ 0 → 71428 ≤ ways B D r) (t : D.card = 5596)
    (m : ∀ i, mass B i ≤ mass B j) : 69 ≤ mass B j := by
  have q := peak28 b a v t m
  have g := (budget b v).1
  have l := deposit b (reverse_fee b a v q (k:=194) (by decide))
  have h := deposit b (reverse_fee b a v (j:=j) (h:=38) (by omega) (k:=491) (by decide))
  have f := deposit b (reverse_fee b a v (j:=j) (h:=62) (by omega) (k:=812) (by decide))
  omega

#print axioms peak69

end Last

end
end PrimeWindows.Gap.Extract.Modular
