module
public import TriadBudget

@[expose] public section


/-!
In a two-class greedy cover, if only the origin is used in its own
class, fix the first point missed in that class by the origin alone.
Earlier points that could obstruct this change inject into repeated
representations in the original cover, with at most one exception.
-/
namespace PrimeWindows.Gap.Extract.Modular.Triad
open Finset Classical
noncomputable section

theorem card_sums (S D : Finset ℕ) : (sums S D).card ≤ S.card*D.card := by
  unfold sums
  exact card_image_le.trans (le_of_eq (card_product S D))

/-- Bound backwards conflicts by overlap. Here Y has residue zero and
X has residue r. D, U and V are the allowed differences of residues
0, r and -r respectively. -/
theorem mirror {X Y D U V S : Finset ℕ} {y : ℕ}
    (coverX : X ⊆ U ∪ sums S D) (coverY : Y ⊆ D ∪ sums S V)
    (nonempty : S.Nonempty)
    (inside : ∀ x ∈ X, ∀ z ∈ S, z < x → x ≤ y → z+(y-x) ∈ Y)
    (first : ∀ t ∈ Y, t < y → t ∈ D) :
    let K := X.filter fun x => x ∉ U ∧ x ≤ y ∧ y-x ∈ V
    K.card + Y.card ≤ 1 + D.card + S.card * V.card := by
  intro K
  let z := S.min' nonempty
  have hz : z ∈ S := S.min'_mem _
  have low (x : ℕ) (hx : x ∈ K) : z ≤ x := by
    obtain ⟨mx,nu,_⟩ := mem_filter.mp hx
    obtain ⟨⟨a,d⟩,mt,rfl⟩ := mem_image.mp ((mem_union.mp (coverX mx)).resolve_left nu)
    exact (S.min'_le _ (mem_product.mp mt).1).trans (Nat.le_add_right ..)
  have step : K.card ≤ (insert y (D ∩ sums S V)).card := by
    apply card_le_card_of_injOn (fun x : ℕ => z+(y-x))
    · intro x hx
      change z+(y-x) ∈ insert y (D ∩ sums S V)
      obtain ⟨mx,_,xy,hv⟩ := mem_filter.mp hx
      rcases (low x hx).eq_or_lt with e|e
      · exact mem_insert.mpr (Or.inl (by omega))
      · exact mem_insert_of_mem (mem_inter.mpr ⟨first _ (inside x mx z hz e xy) (by omega),
          mem_image.mpr ⟨(z,y-x),mem_product.mpr ⟨hz,hv⟩,rfl⟩⟩)
    · intro x hx w hw eq
      have lx := (mem_filter.mp hx).2.2.1
      have lw := (mem_filter.mp hw).2.2.1
      change z+(y-x) = z+(y-w) at eq
      omega
  have one := step.trans (card_insert_le _ _)
  have two := card_le_card coverY
  have three := card_union_add_card_inter D (sums S V)
  have four := card_sums S V
  omega

/-- Greedily fill the second class around the two fixed points 0 and y. -/
theorem refill {X D U K : Finset ℕ} (y : ℕ) (z : 0 ∈ D) :
    ∃ C ⊆ X, (∀ x ∈ C, x ∉ U ∧ x ∉ U.image (y+·) ∧ x ∉ K) ∧
      ¬Meets (· ∈ D) C ∧ X.card ≤ 2*U.card + K.card + C.card*D.card := by
  let R := U ∪ U.image (y+·) ∪ K
  obtain ⟨C,h,free,cov⟩ := greedy (X \ R) D z
  refine ⟨C,h.trans sdiff_subset,?_,free,?_⟩
  · intro x hx
    have m := (mem_sdiff.mp (h hx)).2
    simp only [R,mem_union,not_or] at m
    exact ⟨m.1.1,m.1.2,m.2⟩
  have c : X ⊆ R ∪ sums C D := by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun n => cov (mem_sdiff.mpr ⟨hx,n⟩))
  have m := (card_le_card c).trans (card_union_le ..)
  have n : R.card ≤ 2*U.card + K.card :=
    (card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (by rw [two_mul];exact Nat.add_le_add_left card_image_le _)) _)
  exact m.trans (Nat.add_le_add n (card_sums C D))

#print axioms mirror
#print axioms refill
end
end PrimeWindows.Gap.Extract.Modular.Triad
