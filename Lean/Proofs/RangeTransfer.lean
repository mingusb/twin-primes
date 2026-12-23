module
public import FactorRange
public import TwinSpecification

@[expose] public section


/-! The modular test on the Li–Liu population. The exponent in the
error term is u/(u+v), where the smaller factor satisfies r^v ≤ q^u.
A lower bound on the number of passing rows is an additional question. -/
namespace FactorRange
open ShiftTest.Facts ShiftTransfer.Menu Finset
noncomputable section

def height (u v X : ℕ) := Nat.log 2 (root u v X)
def bases (u v X : ℕ) := tests (height u v X) 2


theorem general {u v X a : ℕ} {bs : List ℕ} (lt : u < v)
    (large : 2^64 ≤ root u v X) (ha : 2 ≤ a) (hs : a ≤ height u v X)
    (incl : (tests (height u v X) a).toFinset ⊆ bs.toFinset) :
    (survivors u v X bs).card - (twins X).card ≤ (1+7*a)*root u v X := by
  let M := root u v X
  let j := height u v X
  let L := j/2
  let B := a*blockBits j a*ShiftTransfer.Menu.length j a
  have mp : 0 < M := lt_of_lt_of_le (by positivity) large
  have hj : 64 ≤ j := Nat.le_log_of_pow_le (by decide) large
  obtain ⟨lo,hi⟩ := control hj ha hs
  have many : 2*M ≤ (Products.words bs (2^B)).card := by
    apply le_trans _ (lo.trans (card_le_card (Products.words_mono le_rfl incl)))
    have s : M < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) M
    exact (Nat.mul_le_mul_left 2 s.le).trans (by
      rw [← pow_succ' 2 (j+1)]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have l : (2^L)^2 ≤ M := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 2)).trans
      (Nat.pow_log_le_self _ mp.ne')
  have price : 2*B ≤ L*(7*a) := by
    have w : 3*j ≤ L*7 := by unfold L; omega
    apply hi.trans
    linarith only [Nat.mul_le_mul_right a w]
  have r : (outer (X+2) M L B bs).card ≤ 7*a*M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < L by unfold L; omega)
    exact (double mp many).trans ((Nat.mul_le_mul_right M price).trans_eq (by ring))
  exact (excess (X:=X) lt L B bs).trans ((Nat.add_le_add l r).trans_eq (by unfold M; ring))

theorem transfer {u v X : ℕ} (lt : u < v) (large : 2^64 ≤ root u v X) :
    ((survivors u v X (bases u v X)).card - (twins X).card)^(u+v)
      ≤ 15^(u+v)*(X+2)^u := by
  have h : 64 ≤ height u v X := Nat.le_log_of_pow_le (by decide) large
  have e := general (bs:=bases u v X) lt large (a:=2) (by decide) (by omega) (by rfl)
  apply (Nat.pow_le_pow_left e _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (root_le (by omega))

set_option exponentiation.threshold 512 in
/-- The 3/4 in Li–Liu's input gives a 3/7 exponent in the error.
The primes tested here are all p ≤ X. This is not an interval claim. -/
theorem li_liu {X : ℕ} (hx : 2^150 ≤ X) :
    ((survivors 3 4 X (bases 3 4 X)).card - (twins X).card)^7 ≤ 15^7*(X+2)^3 := by
  apply transfer (u:=3) (v:=4) (by decide)
  apply root_ge (by decide)
  apply le_trans _ (Nat.pow_le_pow_left (show 2^150 ≤ X+2 by omega) 3)
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)


#print axioms general
#print axioms li_liu
end
end FactorRange
