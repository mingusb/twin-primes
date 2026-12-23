import ScreenIncidence

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Triple (Y)
variable {X p r D : ℕ} {F : Finset ℕ}

/-- Disjoint r-element batches in F. If each one costs at least
D+1, the product over F pays at least (D+1)^s. -/
theorem batch_cost (D r s : ℕ) (g : Tail.Good F) (b : s*r ≤ F.card)
    (v : ∀ A ⊆ F, A.card = r → D < modulus A) :
    (D+1)^s ≤ modulus F := by
  induction s generalizing F with
  | zero => rw [pow_zero]; exact Tail.positive g
  | succ s ih =>
    rw [Nat.succ_mul] at b
    obtain ⟨A,a,t⟩ := Finset.le_card_iff_exists_subset_card.mp (by omega : r ≤ F.card)
    have l : s*r ≤ (F \ A).card := by rw [card_sdiff_of_subset a,t];omega
    have i := ih (g.sub sdiff_subset) l (fun S e => v S (e.trans sdiff_subset))
    rw [pow_succ]
    exact (Nat.mul_le_mul i (v A a t)).trans_eq (prod_sdiff a)

theorem odd_factors (o : Odd p) : Tail.Good p.primeFactors := by
  intro q i
  obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp i
  have z := a.two_le
  obtain ⟨t,u⟩ := o.of_dvd_nat b
  exact ⟨by omega,a⟩

theorem neighbor {k : ℕ} (x : 2 ≤ X) (m : p ∈ rough X k) :
    p+2 ≤ Y X ∧ Odd (p+2) := by
  obtain ⟨a,_⟩ := mem_filter.mp m
  obtain ⟨i,b⟩ := mem_filter.mp a
  obtain ⟨u,v⟩ := mem_Ioc.mp i
  exact ⟨by unfold Y; omega,(b.odd_of_ne_two (by omega)).add_even (by decide)⟩

theorem batch (x : 2 ≤ X) (m : p ∈ sift X) (c : 3*r ≤ (p+2).primeFactors.card) :
    ∃ A ⊆ (p+2).primeFactors, A.card=r ∧ modulus A ≤ bound X := by
  by_contra! a
  obtain ⟨u,v⟩ := neighbor (k:=span X) x m
  have i := batch_cost (bound X) r 3 (odd_factors v) c a
  have j : modulus (p+2).primeFactors ≤ p+2 :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  have h : (((bound X+1)^3:ℕ):ℝ) ≤ Y X := Nat.cast_le.mpr ((i.trans j).trans u)
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,←cube X] at h
  exact (pow_lt_pow_left₀ (Nat.lt_floor_add_one (edge X 3)) (Chen.ep _ _).le
    (by decide : (3:ℕ) ≠ 0)).not_ge h

#print axioms batch_cost
#print axioms odd_factors
#print axioms neighbor
#print axioms batch
end
end GapTwo.Screen
