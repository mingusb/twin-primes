import TransferLimit

/-! An unconditional, finite lower bound for the total mass of nearby
even shifts. The screen is arbitrary. Only prime preservation is used.
The proof does not select shift two. -/
namespace Near
open Finset SieveKit ShiftTransfer ShiftTest.Facts.Products

def start (j : ℕ) := 2^j / (8*j)
def shifts (j : ℕ) := Icc 1 (4*j)
def sample (j : ℕ) (s : Screen) :=
  (Ioc (start j) (2^j)).filter fun p => p%2 = 1 ∧ s.keep p = true
def hits (S : Finset ℕ) (i : ℕ) := S.filter fun p => p+2*i ∈ S
def mass (j : ℕ) (S : Finset ℕ) := ∑ i ∈ shifts j, (hits S i).card
def isolated (j : ℕ) (S : Finset ℕ) := S \ (shifts j).biUnion (hits S)

theorem cut {j : ℕ} (hj : 16 ≤ j) : j ≤ 4 * start j := by
  -- Four times a floor can lose at most three. We use the exact
  -- doubling step instead of dropping the remainder.
  have h : 2*(j-1)*(j-1) ≤ 2^(j-1) := Sparse.enough (by omega)
  have lo : j*j*3 ≤ 2^j := by
    have two := Nat.mul_le_mul_right 2 h
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)] at two
    have e : j-1+1=j := by omega
    nlinarith
  have lt := Nat.lt_mul_div_succ (2^j) (by omega : 0 < 8*j)
  unfold start
  by_contra! small
  nlinarith [Nat.mul_le_mul_left j (show 4*(2^j/(8*j))+1 ≤ j by omega)]

theorem ample {j : ℕ} (hj : 16 ≤ j) (s : Screen) :
    3*2^j ≤ 8*j*(sample j s).card := by
  have a := cut hj
  have sub : smallPrimes (2^j) ⊆ Icc 1 (start j) ∪ sample j s := by
    intro n hn
    obtain ⟨r,pr⟩ := mem_filter.mp hn
    have top := mem_range.mp r
    rcases le_or_gt n (start j) with lo|lo
    · exact mem_union_left _ (mem_Icc.mpr ⟨pr.pos,lo⟩)
    have odd := pr.eq_two_or_odd.resolve_left (by omega)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_Ioc.mpr (by omega),odd,s.safe n (by omega) pr⟩)
  have s₁ := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at s₁
  have s₂ := (many_primes (show 0 < j by omega)).trans (Nat.mul_le_mul_left _ s₁)
  have s₃ : 8*j*start j ≤ 2^j := Nat.mul_div_le _ _
  nlinarith

theorem packing {j : ℕ} (hj : 0 < j) {S : Finset ℕ}
    (bd : ∀ n ∈ S, n ≤ 2^j) (odd : ∀ n ∈ S, n%2 = 1) :
    (isolated j S).card ≤ start j + 1 := by
  let box := fun n : ℕ => n/(8*j)
  have pos : 0 < 8*j := by omega
  have step (p q : ℕ) (hp : p ∈ isolated j S) (hq : q ∈ isolated j S)
      (same : box p = box q) : q ≤ p := by
    by_contra! lt
    obtain ⟨sp,absent⟩ := mem_sdiff.mp hp
    have sq := (mem_sdiff.mp hq).1
    have u := Nat.lt_mul_div_succ q pos
    unfold box at same
    rw [← same,mul_add,mul_one] at u
    have := Nat.mul_div_le p (8*j)
    have := odd p sp
    have := odd q sq
    have eq : p + 2*((q-p)/2) = q := by omega
    apply absent
    apply mem_biUnion.mpr
    refine ⟨(q-p)/2,mem_Icc.mpr (by omega),mem_filter.mpr ⟨sp,?_⟩⟩
    rwa [eq]
  rw [← card_range (start j + 1)]
  apply card_le_card_of_injOn box
  · intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (bd p (mem_sdiff.mp hp).1)))
  intro p hp q hq same
  exact le_antisymm (step q p hq hp same.symm) (step p q hp hq same)

theorem total_mass {j : ℕ} (hj : 16 ≤ j) (s : Screen) :
    2^j ≤ 8*j*mass j (sample j s) := by
  let S := sample j s
  have small := packing (by omega : 0 < j) (S:=S)
    (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2)
    (fun _ h => (mem_filter.mp h).2.1)
  have w : (shifts j).biUnion (hits S) ⊆ S := by
    intro n hn
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp hm).1
  have split : S.card ≤ start j+1+mass j S := by
    rw [← card_sdiff_add_card_eq_card w]
    exact Nat.add_le_add small card_biUnion_le
  have low := (ample hj s).trans (Nat.mul_le_mul_left (8*j) split)
  have edge : 8*j*start j ≤ 2^j := Nat.mul_div_le _ _
  have enough : 8*j ≤ 2^j := by nlinarith [Sparse.enough (show 8 ≤ j by omega)]
  change 2^j ≤ 8*j*mass j S
  nlinarith

#print axioms ample
#print axioms packing
#print axioms total_mass
end Near
