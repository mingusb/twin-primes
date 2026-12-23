module
public import RemainderPairs

@[expose] public section


/-! The price of the equal-word terms can be recovered quantitatively
when the product set is large. This is the same second-moment method
as Gallagher, A larger sieve, Acta Arith. 18 (1971), 77–81. -/
namespace RemainderPairs
open Finset

theorem quantitative {W S : Finset ℕ} {B L M C : ℕ}
    (pos : 0 < W.card) (enough : C ≤ W.card)
    (words : ∀ a ∈ W, a ≤ 2^B) (large : ∀ r ∈ S, r.Prime ∧ 2^L ≤ r)
    (F : ℕ → Finset ℕ)
    (narrow : ∀ r ∈ S, (residues W r).card ≤ M)
    (price : ∀ r ∈ S, (residues W r).card*(F r).card ≤ M) :
    L*(C-M)*(S.biUnion F).card ≤ C*B*M := by
  have local_bound (r : ℕ) (hr : r ∈ S) :
      W.card^2*(C-M)*(F r).card ≤ C*M*(pairs W r).card := by
    let R := (residues W r).card
    let V := (pairs W r).card
    have h : W.card^2*(C-M) ≤ C*R*V := by
      have e : C*W.card^2 ≤ C*(R*(V+W.card)) := Nat.mul_le_mul_left _ (energy W r)
      have t : C*R ≤ W.card*M := Nat.mul_le_mul enough (narrow r hr)
      rw [Nat.mul_sub]
      exact Nat.sub_le_iff_le_add.mpr (by linarith only [e,Nat.mul_le_mul_right W.card t])
    apply (Nat.mul_le_mul_right _ h).trans
    calc
      _ = C*(R*(F r).card)*V := by ring
      _ ≤ C*M*V := Nat.mul_le_mul_right V (Nat.mul_le_mul_left C (price r hr))
  have u := sum_le_sum local_bound
  rw [← mul_sum,← mul_sum] at u
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 2)
  calc
    _ = L*(W.card^2*(C-M)*(S.biUnion F).card) := by ring
    _ ≤ L*(C*M*(∑ r ∈ S, (pairs W r).card)) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ card_biUnion_le).trans u)
    _ = C*M*(L*(∑ r ∈ S, (pairs W r).card)) := by ring
    _ ≤ C*M*(W.card^2*B) := Nat.mul_le_mul_left _ (rare words large)
    _ = _ := by ring

#print axioms quantitative
end RemainderPairs
