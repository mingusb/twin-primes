import LadderSelect

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

variable {P S F A : Finset ℕ} {D R X : ℕ}

theorem separated (h : Tail.Good P) (s : S ⊆ P) :
    (modulus (P \ S)).Coprime (modulus S) := by
  rw [modulus,modulus,Nat.coprime_prod_left_iff]
  intro p i
  obtain ⟨j,k⟩ := mem_sdiff.mp i
  rw [Nat.coprime_prod_right_iff]
  intro q m
  exact (Nat.coprime_primes (h p j).2 (h q (s m)).2).mpr (by rintro rfl; contradiction)

def combine (A B : Finset ℕ) := (A ×ˢ B).image pack

theorem pack_once {B : Finset ℕ} (h : Tail.Good P) (s : S ⊆ P)
    (a : A ⊆ outer (modulus P) D) (b : B ⊆ (modulus (P \ S)).divisors) (r : ∀ f ∈ B, f ≤ R) :
    combine A B ⊆ outer (modulus S) (D*R) ∧ Set.InjOn pack ↑(A ×ˢ B) := by
  have v : modulus (P \ S) ∣ modulus P := (parts s).1 ▸ dvd_mul_right _ (modulus S)
  have k : B ⊆ (modulus P).divisors := fun _ m =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (b m)).1.trans v,(Tail.positive h).ne'⟩
  have u : A ×ˢ B ⊆ outer (modulus P) D ×ˢ B := product_subset_product a (Subset.refl _)
  refine ⟨?_,(distinct k).mono (show (↑(A ×ˢ B):Set (ℕ × ℕ)) ⊆ _ from u)⟩
  intro n i
  have m := image_subset_image u i
  refine mem_filter.mpr ⟨included (Tail.odd_number h) k r m,?_⟩
  obtain ⟨⟨d,f⟩,w,rfl⟩ := mem_image.mp m
  obtain ⟨j,l⟩ := mem_product.mp w
  have c := (mem_filter.mp j).2
  rw [←(parts s).1,Nat.coprime_mul_iff_right] at c
  exact c.2.mul_left (Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp (b l)).1 (separated h s))

#print axioms separated
#print axioms pack_once
end
end GapTwo.Ladder
