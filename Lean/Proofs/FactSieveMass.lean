module
public import FactSieveHarmonic

@[expose] public section


/-! Explicit sieve supports. A prime factor of a coordinate is at most
U, and neither 2 nor q occurs in any support. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

def nodes (U q : ℕ) := (Icc 1 U).filter fun x => ¬ 2 ∣ x ∧ ¬ q ∣ x
def family (U q : ℕ) := (nodes U q ×ˢ nodes U q).image supp
def harmonic (A : Finset ℕ) : ℝ := ∑ x ∈ A, 1 / (x:ℝ)

lemma coordinate {p x U q : ℕ} (hx : x ∈ nodes U q) (d : p ∣ x) :
    p ≤ U ∧ p ≠ 2 ∧ p ≠ q := by
  obtain ⟨g,h,t⟩ := mem_filter.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp g
  exact ⟨(Nat.le_of_dvd lo d).trans hi,fun e => h (e ▸ d),fun e => t (e ▸ d)⟩

lemma factors {U q p : ℕ} {S : Finset ℕ} (hs : S ∈ family U q) (hp : p ∈ S) :
    p.Prime ∧ p ≤ U ∧ 2 < p ∧ p ≠ q := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  obtain ⟨i,j⟩ := mem_product.mp hv
  have pr := Nat.prime_of_mem_primeFactors hp
  have f := (pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).elim
    (coordinate i) (coordinate j)
  exact ⟨pr,f.1,lt_of_le_of_ne pr.two_le f.2.1.symm,f.2.2⟩

lemma valid {U q : ℕ} (hq : q.Prime) : ∀ S ∈ family U q, admissible q S := by
  intro S hs p hp
  obtain ⟨pr,_,gt,ne⟩ := factors hs hp
  exact ⟨pr,gt,(Nat.coprime_primes hq pr).mpr ne.symm⟩

lemma size {U q : ℕ} : ∀ S ∈ family U q, modulus S ≤ U^2 := by
  intro S hs
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  obtain ⟨i,j⟩ := mem_product.mp hv
  obtain ⟨ix,iy⟩ := mem_Icc.mp (mem_filter.mp i).1
  obtain ⟨jx,jy⟩ := mem_Icc.mp (mem_filter.mp j).1
  exact (Nat.le_of_dvd (Nat.mul_pos ix jx) (Nat.prod_primeFactors_dvd _)).trans
    (by rw [sq]; exact Nat.mul_le_mul iy jy)

lemma count (U q : ℕ) : (family U q).card ≤ U^2 := by
  have h : (nodes U q).card ≤ U := by
    calc
      _ ≤ (Icc 1 U).card := card_le_card (fun _ hx => (mem_filter.mp hx).1)
      _ = U := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  refine card_image_le.trans ?_
  rw [card_product,sq]
  exact Nat.mul_le_mul h h

lemma square_harmonic (A : Finset ℕ) :
    harmonic A ^ 2 = ∑ v ∈ A ×ˢ A, worth v := by
  rw [harmonic,sq,sum_mul_sum,sum_product]
  simp only [worth,div_mul_div_comm,mul_one]

theorem mass_lower {q : ℕ} (hq : q.Prime) (U : ℕ) :
    harmonic (nodes U q) ^ 2 ≤ mass (family U q) := by
  let A := nodes U q ×ˢ nodes U q
  have sub : A ⊆ box U := fun _ hv =>
    mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hv).1).1,
      (mem_filter.mp (mem_product.mp hv).2).1⟩
  have m : ∀ v ∈ A, supp v ∈ family U q := fun _ hv => mem_image_of_mem _ hv
  rw [square_harmonic,← sum_fiberwise_of_maps_to m worth]
  apply sum_le_sum
  intro S hs
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun v => supp v = S) sub)
    (fun _ _ _ => by unfold worth; positivity)).trans (block_upper (valid hq S hs))

#print axioms mass_lower
end
end ShiftTest.Facts.Sieve
