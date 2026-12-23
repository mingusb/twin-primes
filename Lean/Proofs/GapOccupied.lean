module
public import GapRightTickets

@[expose] public section


/-! Each eligible pair of indices occurs on every sufficiently late
interval. It also forces a separate prime before the short pair. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section
open Multi

def Located (x M a i : ℕ) (z : Event) :=
  z ∈ longer 1 x 1000000 ∧ tip i-154 ≤ z.2 ∧ z.2 ≤ tip i ∧
    z.1+z.2 ≡ a+tip i [MOD modulus mods] ∧
    ∃ prev ∈ band x, Consecutive prev z.1 ∧ M < z.1-prev

theorem pad (M : ℕ) : ∃ L ≥ M, modulus mods ∣ L :=
  ⟨modulus mods*(M+1),by rw [bigM];omega,dvd_mul_right ..⟩

theorem placed (src : LocalScores) (no : ¬RecursWithin 154)
    {H : Finset ℕ} {a i : ℕ} (steps : i < 6409)
    (card : H.card = 34) (ok : ∀ p ∈ mods, good H p a)
    (close : ∀ u ∈ H, u = tip i ∨ u ≤ 154) (M : ℕ) :
    ∃ k, ∀ x ≥ k, ∃ z, Located x M a i z := by
  obtain ⟨L,large,dv⟩ := pad M
  let S := H.image (fun z => z+L)
  have c : S.card = 34 := by
    rw [show S = H.image (fun z => z+L) from rfl,card_image_of_injective _
      (fun _ _ h => Nat.add_right_cancel h),card]
  have goodS (p) (h : p ∈ mods) : good S p a := by
    intro u w t
    obtain ⟨z,m,rfl⟩ := mem_image.mp w
    have e : p ∣ L := dvd_trans (Finset.dvd_prod_of_mem _ h) dv
    rw [← Nat.add_assoc] at t
    exact ok p h z m ((Nat.dvd_add_left e).mp t)
  have ad : Admissible S := admissible_good c goodS
  have lo : ∀ u ∈ S, M ≤ u := by
    intro u hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    omega
  have top : 312 ≤ tip i ∧ tip i ≤ 1000000 := by unfold tip; omega
  have up : ∀ u ∈ S, u ≤ tip i+L := by
    intro u hu
    obtain ⟨z,w,rfl⟩ := mem_image.mp hu
    have := close z w
    omega
  have inc' : ∀ p ∈ mods, p ≤ tip i+L := fun p h => by have := low p h; omega
  obtain ⟨k,u⟩ := choose_block src c ad up pr inc' goodS (by decide : 0 < 4)
  obtain ⟨t,h⟩ := before src
  obtain ⟨B,hB⟩ := separation no
  refine ⟨k+t+4*(tip i+L)+B+3,fun x hx => ?_⟩
  obtain ⟨r,rr,rx,rn⟩ := h x (by omega)
  obtain ⟨n,⟨w,v⟩,f,tag,b,l⟩ := u (x + x/3) (by omega)
  obtain ⟨u,mu,j,mj,z,A,prev,gap,big⟩ := first_gap lo up f b (by omega) l
  have al : r ≤ A := le_of_not_gt (fun h => prev.2.2.2 r h (by omega) rr)
  have ag := prev.2.2.1
  have il := up u mu
  have bef : A ∈ band x := mem_Ioc.mpr ⟨by omega,by omega⟩
  have lies : n+u ∈ band x := mem_Ioc.mpr ⟨by omega,by omega⟩
  have win : interval 1 x (n+u) := ⟨by omega,by omega⟩
  have jump := hB (n+u) (n+j) (by omega) gap.2.2.1 gap.1 gap.2.1
  have size : tip i-154 ≤ j-u ∧ j-u ≤ tip i ∧ j = tip i+L := by
    obtain ⟨v,vh,rfl⟩ := mem_image.mp mu
    obtain ⟨s,sh,rfl⟩ := mem_image.mp mj
    have au := close v vh
    have := close s sh
    omega
  have eq : n+u+(j-u) = n+j := by omega
  refine ⟨(n+u,j-u),?_,size.1,size.2.1,?_,A,bef,prev,big⟩
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨lies,mem_Icc.mpr (by dsimp; omega)⟩,?_⟩,win⟩,by dsimp;omega⟩
    change Consecutive (n+u) (n+u+(j-u))
    rwa [eq]
  change n+u+(j-u) ≡ a+tip i [MOD modulus mods]
  rw [eq,size.2.2,← Nat.add_assoc]
  exact ((tag.add_right _).add dv.modEq_zero_nat).trans (by rw [Nat.add_zero])

#print axioms placed

end
end PrimeWindows.Gap.Progression.Right
