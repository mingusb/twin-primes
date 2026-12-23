import ProductBudget
import MenuGrowth

/-! Square-root additive error, with a logarithmic-power list of bases.
Use all prime bases through the certified cutoff. Arbitrary extra bases,
duplicates and reorderings are allowed. -/
namespace ShiftTransfer.Menu
open Finset SieveKit ShiftTest ShiftTest.Facts Products
noncomputable section

def stage (X : ℕ) := Nat.log 2 X / 2

theorem scale {X : ℕ} (hx : 0 < X) :
    (2^stage X)^2 ≤ X ∧ 2*(2*X+2).sqrt ≤ 2^(stage X+3) := by
  have h : X < (2^(stage X+1))^2 := by
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold stage; omega))
  have lim : (2*X+2).sqrt ≤ 2^(stage X+2) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [pow_succ 2 (stage X+1),mul_pow]
    have b : (2*X+2).sqrt^2 ≤ 2*X+2 := by rw [sq]; exact Nat.sqrt_le _
    omega
  constructor
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 2)).trans
      (Nat.pow_log_le_self _ hx.ne')
  rw [pow_succ' 2 (stage X+2)]
  exact Nat.mul_le_mul_left 2 lim

theorem root_error {X b a : ℕ} {bs : List ℕ} (hx : 2^128 ≤ X)
    (ha : 2 ≤ a) (short : a ≤ stage X) (size : 2*X+2 < (b+1)^3)
    (includes : (tests (stage X) a).toFinset ⊆ bs.toFinset) :
    pairCount X (cheap b bs) - T X ≤ 3*a*(2*X+2).sqrt := by
  let j := stage X
  have l : 128 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hx
  have hj : 64 ≤ j := by unfold j stage; omega
  have hb : 3 ≤ b := by
    by_contra! z
    have h := size.trans_le (Nat.pow_le_pow_left (by omega : b+1 ≤ 3) 3)
    omega
  obtain ⟨lo,hi⟩ := scale (by omega : 0 < X)
  obtain ⟨s,v⟩ := control hj ha short
  have w := hi.trans (s.trans (card_le_card (words_mono le_rfl includes)))
  have c := certificate (by omega) hb size lo w
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j by omega)
  exact c.trans ((Nat.mul_le_mul_right (2*X+2).sqrt v).trans_eq (by ring))

theorem quadratic {X b : ℕ} (hx : 2^128 ≤ X) (size : 2*X+2 < (b+1)^3) :
    cutoff (stage X) 2 ≤ (32*stage X)^2 ∧
    pairCount X (cheap b (tests (stage X) 2)) - T X ≤ 6*(2*X+2).sqrt := by
  have j : 64 ≤ stage X := by
    have := Nat.le_log_of_pow_le (by decide) hx
    unfold stage
    omega
  have s := menu_size (a:=2) (by omega : 0 < stage X) (by decide)
  constructor
  · simpa only [show 2-1=1 by rfl,pow_one,← mul_assoc,show (2:ℕ)*8*2=32 by decide] using s
  exact root_error hx (a:=2) (by decide) (by omega) size (by rfl)

theorem conclude (a : ℕ) (ha : 2 ≤ a)
    (many : ∀ K : ℕ, ∃ X > K, ∃ b : ℕ, 2*X+2 < (b+1)^3 ∧
      3*a*(2*X+2).sqrt < pairCount X (cheap b (tests (stage X) a))) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro K
  obtain ⟨X,h,b,size,ok⟩ := many (max K (max (2^128) (2^(2*a))))
  obtain ⟨hK,hx⟩ := max_lt_iff.mp h
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hx
  have le : a ≤ stage X := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hv.le
    unfold stage
    omega
  have e := root_error hu.le ha le size
    (bs:=tests (stage X) a) (by rfl)
  exact ⟨X,hK,(TwinClosure.gap_iff X).mpr (by omega)⟩

#print axioms root_error
#print axioms quadratic
#print axioms conclude
end
end ShiftTransfer.Menu
