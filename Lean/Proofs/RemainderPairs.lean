module
public import FixedSmall
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section


/-! A finite collision bound in the spirit of Gallagher's larger sieve.
An ordered pair of different words can agree at only a bounded number
of large primes. We keep every coincidence, excluding the diagonal. -/
namespace RemainderPairs
open Finset ShiftTest.Facts.Fixed

def residues (W : Finset ℕ) (r : ℕ) := W.image (· % r)
def pairs (W : Finset ℕ) (r : ℕ) :=
  (W ×ˢ W).filter fun u => u.1 ≠ u.2 ∧ u.1 % r = u.2 % r

theorem energy (W : Finset ℕ) (r : ℕ) :
    W.card^2 ≤ (residues W r).card * ((pairs W r).card + W.card) := by
  let R := residues W r
  let F (t : ℕ) := W.filter fun a => a%r = t
  let P := (W ×ˢ W).filter fun u => u.1%r = u.2%r
  have first : W.card = ∑ t ∈ R, (F t).card :=
    card_eq_sum_card_fiberwise (f:=fun n => n%r) (fun _ h => mem_image_of_mem _ h)
  have second : P.card = ∑ t ∈ R, (F t).card^2 := by
    have map : Set.MapsTo (fun u : ℕ × ℕ => u.1%r) P R :=
      fun _ h => mem_image_of_mem _ (mem_product.mp (mem_filter.mp h).1).1
    rw [card_eq_sum_card_fiberwise map]
    refine sum_congr rfl fun t _ => ?_
    rw [sq,← card_product]
    congr 1
    ext ⟨x,y⟩
    simp only [P,F,mem_filter,mem_product]
    grind
  have sub : P ⊆ pairs W r ∪ W.image (fun a => (a,a)) := by
    intro u hu
    obtain ⟨w,h⟩ := mem_filter.mp hu
    by_cases e : u.1 = u.2
    · exact mem_union_right _ (mem_image.mpr ⟨u.1,(mem_product.mp w).1,Prod.ext rfl e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨w,e,h⟩)
  have s : P.card ≤ (pairs W r).card + W.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have cs := sq_sum_le_card_mul_sum_sq (s:=R) (f:=fun t => (F t).card)
  rw [← first,← second,Nat.cast_id] at cs
  exact cs.trans (Nat.mul_le_mul_left _ s)

theorem many (W : Finset ℕ) (r : ℕ) (h : 2*(residues W r).card ≤ W.card) :
    W.card^2 ≤ 2*(residues W r).card*(pairs W r).card := by
  have a := Nat.mul_le_mul_right W.card h
  nlinarith only [a,energy W r]

theorem rare {W S : Finset ℕ} {B L : ℕ} (words : ∀ a ∈ W, a ≤ 2^B)
    (large : ∀ r ∈ S, r.Prime ∧ 2^L ≤ r) :
    L*(∑ r ∈ S, (pairs W r).card) ≤ W.card^2*B := by
  let atPair (u : ℕ × ℕ) := S.filter fun r => u.1 ≠ u.2 ∧ u.1 % r = u.2 % r
  have bound (u : ℕ × ℕ) (hu : u ∈ W ×ˢ W) :
      L*(atPair u).card ≤ B := by
    have sub : atPair u ⊆ largeFactors L (delta u.1 u.2) := by
      intro r hr
      obtain ⟨i,ne,e⟩ := mem_filter.mp hr
      exact delta_mem (large r i).1 (large r i).2 ne e
    apply (Nat.mul_le_mul_left L (card_le_card sub)).trans
    apply bounded_factors
    have a := words _ (mem_product.mp hu).1
    have b := words _ (mem_product.mp hu).2
    unfold delta
    omega
  have eq : (∑ r ∈ S, (pairs W r).card) = ∑ u ∈ W ×ˢ W, (atPair u).card := by
    simp only [pairs,atPair,card_filter]
    rw [sum_comm]
  rw [eq, mul_sum]
  simpa only [card_product,smul_eq_mul,sq] using sum_le_card_nsmul _ _ _ bound

/-- The set paid for at r need not be disjoint from any other set.
If its size times the number of occupied residues is at most M,
the union has cardinality at most 2BM/L. -/
theorem budget {W S : Finset ℕ} {B L M : ℕ} (nw : 0 < W.card)
    (words : ∀ a ∈ W, a ≤ 2^B) (large : ∀ r ∈ S, r.Prime ∧ 2^L ≤ r)
    (F : ℕ → Finset ℕ)
    (narrow : ∀ r ∈ S, 2*(residues W r).card ≤ W.card)
    (price : ∀ r ∈ S, (residues W r).card*(F r).card ≤ M) :
    L*(S.biUnion F).card ≤ 2*B*M := by
  have local_bound (r : ℕ) (hr : r ∈ S) :
      W.card^2*(F r).card ≤ 2*M*(pairs W r).card := by
    apply (Nat.mul_le_mul_right _ (many W r (narrow r hr))).trans
    calc
      _ = 2*((residues W r).card*(F r).card)*(pairs W r).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (price r hr))
  have sum := sum_le_sum local_bound
  rw [← mul_sum,← mul_sum] at sum
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < W.card^2)
  calc
    _ ≤ W.card^2*(L*(∑ r ∈ S, (F r).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
    _ = L*(W.card^2*(∑ r ∈ S, (F r).card)) := by ring
    _ ≤ L*(2*M*(∑ r ∈ S, (pairs W r).card)) := Nat.mul_le_mul_left _ sum
    _ = 2*M*(L*(∑ r ∈ S, (pairs W r).card)) := by ring
    _ ≤ 2*M*(W.card^2*B) := Nat.mul_le_mul_left _ (rare words large)
    _ = _ := by ring

/-- Retaining the diagonal removes the large-dictionary requirement.
H prices the aggregate contribution of identical words. -/
theorem allowance {W S : Finset ℕ} {B L M H : ℕ} (nw : 0 < W.card)
    (words : ∀ a ∈ W, a ≤ 2^B) (large : ∀ r ∈ S, r.Prime ∧ 2^L ≤ r)
    (F : ℕ → Finset ℕ) (price : ∀ r ∈ S, (residues W r).card*(F r).card ≤ M)
    (room : L*S.card ≤ H*W.card) :
    L*(S.biUnion F).card ≤ (B+H)*M := by
  have local_bound (r : ℕ) (hr : r ∈ S) :
      W.card^2*(F r).card ≤ ((pairs W r).card+W.card)*M := by
    apply (Nat.mul_le_mul_right _ (energy W r)).trans
    rw [mul_comm (residues W r).card,mul_assoc]
    exact Nat.mul_le_mul_left _ (price r hr)
  have v := sum_le_sum local_bound
  rw [← mul_sum,← sum_mul,sum_add_distrib,sum_const,smul_eq_mul] at v
  have cover : L*((∑ r ∈ S, (pairs W r).card)+S.card*W.card) ≤ W.card^2*(B+H) := by
    rw [mul_add, ← mul_assoc L S.card]
    exact (Nat.add_le_add (rare words large) (Nat.mul_le_mul_right _ room)).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < W.card^2)
  rw [mul_left_comm (W.card^2) L]
  apply (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ card_biUnion_le).trans v)).trans
  rw [← mul_assoc L,← mul_assoc (W.card^2) (B+H)]
  exact Nat.mul_le_mul_right _ cover

#print axioms allowance
#print axioms budget
end RemainderPairs
