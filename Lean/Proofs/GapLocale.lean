module
public import GapPreceded
public import GapBandPrice

@[expose] public section


/-! Apply a finite selection theorem inside a single interval, with
a separate adjustable minimum size for the preceding prime gap. -/
namespace PrimeWindows.Gap.Extract
open Finset
open Classical Progression
noncomputable section

open ShiftTest

def WitnessAt (M x d : ℕ) :=
  ∃ a ∈ band x, ∃ p ∈ band x, ∃ q, Consecutive a p ∧ Consecutive p q ∧
    M < p-a ∧ q-p = d

theorem before (src : LocalScores) :
    ∃ k, ∀ x ≥ k, ∃ r : ℕ, r.Prime ∧ x < r ∧ r ≤ x + x/3 := by
  obtain ⟨k,u⟩ := select_filled src data34.1 check34 data34.2.2.2.1 (by decide : 0 < 6)
  refine ⟨k+1000,fun x h => ?_⟩
  obtain ⟨n,⟨a,b⟩,_,_,z⟩ := u x (by omega)
  obtain ⟨i,hi,_,_,_,p,_⟩ := two_hits z
  have lo := data34.2.2.2.1 i hi
  exact ⟨n+i,p,by omega,by omega⟩

theorem fixed_row (src : LocalScores) (M : ℕ) {H : Finset ℕ} (card : H.card = 34)
    (adm : Admissible H) :
    ∃ k, ∀ x ≥ k, Meets (WitnessAt M x) H := by
  let S := H.image (fun z => 1*z+M)
  have c : S.card = 34 := by
    rw [show S = H.image (fun z => z+M) by simp [S]]
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),card]
  have ad : Admissible S := affine (fun p hp => Or.inr (adm p hp))
  have lo : ∀ i ∈ S, M ≤ i := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    omega
  have up : ∀ i ∈ S, i ≤ S.sup id := fun _ t => le_sup (f := id) t
  obtain ⟨k,u⟩ := select_filled src c ad up (by decide : 0 < 4)
  obtain ⟨t,h⟩ := before src
  refine ⟨k+t+4*S.sup id+3,fun x hx => ?_⟩
  obtain ⟨r,pr,rx,rn⟩ := h x (by omega)
  obtain ⟨n,⟨w,v⟩,f,b,l⟩ := u (x + x/3) (by omega)
  obtain ⟨i,mi,j,mj,z,a,prev,gap,big⟩ := first_gap lo up f b (by omega) l
  have la : r ≤ a := le_of_not_gt (fun h => prev.2.2.2 r h (by omega) pr)
  have ab := prev.2.2.1
  have il := up i mi
  have left : a ∈ band x := mem_Ioc.mpr ⟨by omega,by omega⟩
  have right : n+i ∈ band x := mem_Ioc.mpr ⟨by omega,by omega⟩
  obtain ⟨i',hi,rfl⟩ := mem_image.mp mi
  obtain ⟨j',hj,rfl⟩ := mem_image.mp mj
  exact ⟨i',hi,j',hj,by omega,a,left,_,right,_,prev,gap,big,by omega⟩

theorem common {ι : Type} (A : Finset ι) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ A, ∃ k, ∀ x ≥ k, P i x) :
    ∃ k, ∀ x ≥ k, ∀ i ∈ A, P i x := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨a,u⟩ := h i (mem_insert_self ..)
    obtain ⟨b,v⟩ := ih (fun j m => h j (mem_insert_of_mem m))
    refine ⟨a+b,fun x hx j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|m
    · exact u x (by omega)
    exact v x (by omega) j m

theorem local_density (src : LocalScores) (M L : ℕ) :
    ∃ k, ∀ x ≥ k, L/180 ≤ Tally (WitnessAt M x) 0 L := by
  let C := (range (L+1)).powerset.filter (fun H => H.card = 34 ∧ Admissible H)
  obtain ⟨k,e⟩ := common C (P := fun H x => Meets (WitnessAt M x) H)
    (fun H h => fixed_row src M (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  refine ⟨k,fun x hx => ?_⟩
  let E := fun d => L < d ∨ WitnessAt M x d
  have full : Captures E := by
    intro S c a
    have ne := card_pos.mp (show 0 < S.card by omega)
    let b := S.min' ne
    have mb := min'_mem S ne
    have low (i) (hi : i ∈ S) : b ≤ i := min'_le _ _ hi
    by_cases long : ∃ j ∈ S, L < j-b
    · obtain ⟨j,h,m⟩ := long
      exact ⟨b,mb,j,h,by omega,Or.inl m⟩
    push Not at long
    let T := S.image (fun j => j-b)
    have size : T.card = 34 := by
      have inj : Set.InjOn (fun j => j-b) (S : Set ℕ) := by
        intro i hi j hj t
        dsimp at t
        have := low i hi
        have := low j hj
        omega
      exact (card_image_of_injOn inj).trans c
    have adm : Admissible T := by
      intro p hp
      obtain ⟨u,lt,off⟩ := a p hp
      let y := (p-b%p+u)%p
      refine ⟨y,Nat.mod_lt _ hp.pos,?_⟩
      intro z hz bad
      obtain ⟨j,t,rfl⟩ := mem_image.mp hz
      have eq : j-b ≡ p-b%p+u [MOD p] := bad
      have v := eq.add_left b
      rw [Nat.add_sub_of_le (low j t)] at v
      have au : b+(p-b%p+u) ≡ u [MOD p] := by
        have em : b ≡ b%p [MOD p] := (Nat.mod_mod ..).symm
        refine (em.add_right _).trans ?_
        rw [← Nat.add_assoc,Nat.add_sub_of_le (Nat.mod_lt b hp.pos).le]
        exact (Nat.modulus_modEq_zero.add_right u).trans (by rw [zero_add])
      exact off j t ((show j % p = u % p from v.trans au).trans (Nat.mod_eq_of_lt lt))
    have sub : T ⊆ range (L+1) := by
      intro z hz
      obtain ⟨j,m,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.lt_succ_of_le (long j m))
    obtain ⟨i,hi,j,hj,l,w⟩ := e x hx T (mem_filter.mpr ⟨mem_powerset.mpr sub,size,adm⟩)
    obtain ⟨u,t,rfl⟩ := mem_image.mp hi
    obtain ⟨v,f,rfl⟩ := mem_image.mp hj
    have := low u t
    refine ⟨u,t,v,f,by omega,Or.inr ?_⟩
    rwa [show v-u=v-b-(u-b) by omega]
  have q := lower_count (transfer full) L
  refine q.trans (card_le_card ?_)
  intro d hd
  simp only [mem_filter] at hd
  obtain ⟨l,z⟩ := hd
  have := (mem_Ioc.mp l).2
  exact mem_filter.mpr ⟨l,z.resolve_left (by omega)⟩

#print axioms local_density

end

end PrimeWindows.Gap.Extract
