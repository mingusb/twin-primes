module
public import PairAverage

@[expose] public section


/-! Average over the rectangle [0,2D) × [0,D). This gives a bound
uniform over the cost M, including fractional costs after clearing
denominators. It applies to the same two bases as PartnerFive. -/
namespace PrimeWindows.Benchmark.Rectangle
open Finset RemainderPairs ShiftTest.Facts.Fixed Classical
noncomputable section

theorem residue_bound {p : ℕ} (hp : p.Prime) (pos : 0 < period pair p) (a b : ℕ) :
    (residues (dict a b) p).card ≤ period pair p := by
  have sub : dict a b ⊆ dictionary pair (a+b) := by
    intro n hn
    obtain ⟨z,member,rfl⟩ := mem_image.mp hn
    refine mem_image.mpr ⟨index z,grid_mem.mpr ?_,(asWord _).symm⟩
    obtain ⟨x,y⟩ := mem_product.mp member
    have l := mem_range.mp x
    have h := mem_range.mp y
    intro i
    unfold index
    split <;> omega
  apply le_trans _ (residue_card pair hp pos (a+b))
  exact card_le_card (Finset.image_mono _ sub)

theorem averaged {L D : ℕ} (l : 3 < 2^L) :
    5*(L*((∑ p ∈ sieve pair L (D^3), (pairs (dict (2*D) D) p).card) +
      (sieve pair L (D^3)).card*(dict (2*D) D).card)) ≤ 11*D*(dict (2*D) D).card^2 := by
  have h := cost (2*D) D l (sieved pair (L:=L) (R:=D^3))
  have s := sieve_card pair L (D^3)
  rw [dict_card]
  nlinarith only [h,Nat.mul_le_mul_right (2*D*D) s]

theorem quota {L D M : ℕ} (l : 3 < 2^L) (d : 0 < D)
    (f : ℕ → ℕ) (pay : ∀ p ∈ sieve pair L (D^3), period pair p*f p ≤ M) :
    5*(L*(∑ p ∈ sieve pair L (D^3), f p)) ≤ 11*D*M := by
  let W := dict (2*D) D
  let S := sieve pair L (D^3)
  have nw : 0 < W.card := by unfold W; rw [dict_card]; positivity
  have local_bound (p : ℕ) (hp : p ∈ S) :
      W.card^2*f p ≤ ((pairs W p).card+W.card)*M := by
    apply (Nat.mul_le_mul_right _ (energy W p)).trans
    have pr := (sieved pair _ hp).1
    have tag := (mem_filter.mp hp).2.2
    rw [mul_comm (residues W p).card,mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _
      (residue_bound pr tag (2*D) D)).trans (pay p hp))
  have v := sum_le_sum local_bound
  rw [←mul_sum,←sum_mul,sum_add_distrib,sum_const,smul_eq_mul] at v
  have est := (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left L v)).trans
    (show _ ≤ 11*D*W.card^2*M by
      rw [← mul_assoc L,← mul_assoc 5]
      exact Nat.mul_le_mul_right _ (averaged l))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < W.card^2)
  change W.card^2*(5*(L*∑ p ∈ S, f p)) ≤ W.card^2*(11*D*M)
  rw [mul_left_comm _ 5,mul_left_comm _ L]
  exact est.trans_eq (by ring)

theorem better_box {L D : ℕ} (l : 3 < 2^L) (d : 0 < D) (M : ℕ) :
    5*(L*(box pair L M D).card) ≤ 11*D*M := by
  apply le_trans _ (quota (M:=M) l d (fun p => (line pair M p).card) ?_)
  · apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact card_biUnion_le
  intro p _
  apply (Nat.mul_le_mul_left _ (show (line pair M p).card ≤ M/period pair p by
    apply card_image_le.trans
    rw [Nat.card_Icc,Nat.add_sub_cancel])).trans
  exact Nat.mul_div_le _ _

#print axioms averaged
#print axioms quota
#print axioms better_box
end
end PrimeWindows.Benchmark.Rectangle
