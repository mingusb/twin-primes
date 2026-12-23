module
public import GapLabelJoint

@[expose] public section


/-! Count the residues of actual retained starts. The upper bound can
only decrease when the omitted residues overlap less than expected. -/
namespace PrimeWindows.Gap.Flanks
open Finset Classical Progression ShiftTest
noncomputable section

def residues (S : Finset ℕ) (m : ℕ) := S.image (fun n => n%m)
def prohibited (H : Finset ℕ) (p : ℕ) := H.image (fun h => (p-h%p)%p)

variable {H S : Finset ℕ} {x p q Z r s a : ℕ}

theorem residue_cap (pr : Nat.Prime p) (le : p ≤ Z) (ok : ∀ n ∈ S, Clear H Z n) :
    (residues S p).card ≤ p-(prohibited H p).card := by
  have dis : Disjoint (residues S p) (prohibited H p) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,h⟩ := mem_image.mp hj
    apply (ok n hn t ht p pr le)
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,←h,Nat.mod_add_mod,
      Nat.sub_add_cancel (Nat.mod_lt t pr.pos).le,Nat.mod_self]
  have sub : residues S p ∪ prohibited H p ⊆ range p := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨n,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ pr.pos)
    obtain ⟨n,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ pr.pos)
  have u := card_le_card sub
  rw [card_union_of_disjoint dis,card_range] at u
  omega

theorem product_cap (cop : Nat.Coprime q p) (lo : 0 < q) (hi : 0 < p) :
    (residues S (q*p)).card ≤ (residues S q).card * (residues S p).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun i => (i%q,i%p))
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    change (n%(q*p)%q,n%(q*p)%p) ∈ residues S q ×ˢ residues S p
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q p),Nat.mod_mod_of_dvd _ (dvd_mul_left p q)]
    exact mem_product.mpr ⟨mem_image_of_mem _ hn,mem_image_of_mem _ hn⟩
  · intro i hi' j hj eq
    have m := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      (show i ≡ j [MOD q] ∧ i ≡ j [MOD p] from ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩)
    have small (t) (ht : t ∈ residues S (q*p)) : t < q*p := by
      obtain ⟨n,_,rfl⟩ := mem_image.mp ht
      exact Nat.mod_lt _ (Nat.mul_pos lo hi)
    exact m.eq_of_lt_of_lt (small _ hi') (small _ hj)

structure WheelCap (H : Finset ℕ) (Z q r : ℕ) : Prop where
  pos : 0 < q
  safe : ∀ p : ℕ, p.Prime → 156 < p → ¬ p ∣ q
  bound : ∀ S : Finset ℕ, (∀ n ∈ S, Clear H Z n) →
    ∀ a, (∀ n ∈ S, n%qstep = a) → (residues S q).card ≤ r

theorem seed_wheel (H Z) : WheelCap H Z qstep 1 := by
  refine ⟨by decide,qstep_good,fun S _ a h => ?_⟩
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  exact (h m hm).trans (h n hn).symm

theorem WheelCap.step (w : WheelCap H Z q r) (pr : Nat.Prime p) (small : p ≤ 156)
    (cop : Nat.Coprime q p) (le : p ≤ Z) (cap : p-(prohibited H p).card ≤ s) :
    WheelCap H Z (q*p) (r*s) := by
  refine ⟨Nat.mul_pos w.pos pr.pos,?_,fun S ok a mod => ?_⟩
  · intro t h l d
    rcases h.dvd_mul.mp d with b|b
    · exact w.safe t h l b
    have := Nat.le_of_dvd pr.pos b
    omega
  exact (product_cap cop w.pos pr.pos).trans (Nat.mul_le_mul (w.bound S ok a mod)
    ((residue_cap pr le ok).trans cap))

#print axioms WheelCap.step
end
end PrimeWindows.Gap.Flanks
