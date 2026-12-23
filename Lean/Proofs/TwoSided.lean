module
public import ShiftTransfer
public import SparseBound

@[expose] public section


/-! Screen both endpoints, starting from every integer. The scores used
on this page require no list of input primes or semiprimes. The error
estimate does not say how many pairs of integers pass both screens. -/
namespace ShiftTransfer
open SieveKit SieveFusion Finset ShiftTest ShiftTest.Facts Products Fixed

def count (X b : ℕ) := pairCount X (cheap b [2,3])

theorem exceptions_up_to {N X b : ℕ} (range : N ≤ 2*X+2) (big : N < (b+1)^3) :
    errs (cheap b [2,3]) N ⊆ exceptions23 X := by
  classical
  intro n hm
  obtain ⟨w,ok,bad⟩ := mem_filter.mp hm
  obtain ⟨lo,hi⟩ := mem_Ioc.mp w
  obtain ⟨f,ns,h⟩ := test.mp ok
  have few := thin (by omega : 1 < n) (hi.trans_lt big) bad f
  have g : ∀ a ∈ [2,3], a^(n-1) ≡ 1 [MOD n] := by
    intro a ha
    apply (h a ha).resolve_left
    intro d
    simp at ha
    obtain h | h := ha <;> subst a <;>
      have := Nat.le_of_dvd (by decide) d <;> omega
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),false_positive23 (by omega) bad few
    ⟨ns,g 2 (by simp),g 3 (by simp)⟩⟩

theorem exceptions {X b : ℕ} (big : 2*X+2 < (b+1)^3) :
    errs (cheap b [2,3]) (2*X+2) ⊆ exceptions23 X :=
  exceptions_up_to le_rfl big

theorem excess {X b : ℕ} (hx : 3 ≤ X) (big : 2*X+2 < (b+1)^3) :
    T X ≤ count X b ∧ count X b - T X ≤ 2*(exceptions23 X).card := by
  obtain ⟨l,u⟩ := pair_bounds hx (cheap b [2,3])
  have w := Nat.mul_le_mul_left 2 (card_le_card (exceptions big))
  unfold count
  exact ⟨l,by omega⟩

theorem aggregate {X a : ℕ} (e : a ≤ 2*(exceptions23 X).card) :
    (height 2 (2*X+2)*a)^3 ≤ 52^3*(64*(2*X+2))^2 := by
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left (height 2 (2*X+2)) e) 3).trans
  rw [mul_left_comm,mul_pow]
  apply (Nat.mul_le_mul_left _ (pair_bound X)).trans
  rw [← mul_assoc,← mul_pow]
  exact le_rfl

theorem explicit {X b : ℕ} (hx : 3 ≤ X) (big : 2*X+2 < (b+1)^3) :
    (height 2 (2*X+2)*(count X b - T X))^3 ≤ 52^3*(64*(2*X+2))^2 :=
  aggregate (excess hx big).2

/-- The growing list also works twice, with the same worst-case loss
for either endpoint. Extra tests retain this estimate. -/
theorem sparse {X b : ℕ} {bs : List ℕ} (hx : 3 ≤ X) (hn : 2^128 ≤ 2*X+2)
    (big : 2*X+2 < (b+1)^3) (full : (Sparse.tests X).toFinset ⊆ bs.toFinset) :
    (pairCount X (cheap b bs) - T X)^2 ≤ 4*((2*X+2)*2^(8*(Sparse.rank (2*X+2)+1))) := by
  let A := Sparse.primes (Sparse.eight hn)
  have all : ∀ i, A.b i ∈ bs := fun i =>
    List.mem_toFinset.mp (full (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have s := card_le_card (false_pairs big A all)
  have v := pair_bounds hx (cheap b bs)
  have e : pairCount X (cheap b bs) - T X ≤ 2*(possible A (2*X+2)).card := by omega
  apply (Nat.pow_le_pow_left e 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left 4 (Sparse.raw hn)

theorem on_gap {X b : ℕ} (hx : 3 ≤ X) (big : 2*X+2 < (b+1)^3)
    (beats : 52^3*(64*(2*X+2))^2 < (height 2 (2*X+2)*count X b)^3) :
    TwinClosure.Gap X := by
  apply (TwinClosure.gap_iff X).mpr
  by_contra! zero
  have h := explicit hx big
  rw [Nat.eq_zero_of_le_zero zero, Nat.sub_zero] at h
  exact beats.not_ge h

theorem close
    (h : ∀ B : ℕ, ∃ X > B, ∃ b : ℕ, 2*X+2 < (b+1)^3 ∧
      52^3*(64*(2*X+2))^2 < (height 2 (2*X+2)*count X b)^3) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro B
  obtain ⟨X,lower,b,big,many⟩ := h (B+3)
  exact ⟨X,by omega,on_gap (by omega) big many⟩

#print axioms explicit
#print axioms sparse
#print axioms close
end ShiftTransfer
