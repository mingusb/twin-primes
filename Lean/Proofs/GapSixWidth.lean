module
public import GapPreceded
public import GapNarrow

@[expose] public section


/-! Optimal diameter for the 34-position method with every
difference divisible by six, and the resulting dilation statement. -/
namespace PrimeWindows.Gap.Extract
open Finset
open Classical Progression
noncomputable section

def sixPattern : Finset ℕ :=
  [0,2,4,5,7,9,10,12,15,17,18,19,22,23,24,28,29,30,32,33,35,37,38,39,40,
   42,43,44,45,49,50,52,53,54].toFinset.image (6*·)

set_option maxHeartbeats 4200000 in
theorem sixData : sixPattern.card = 34 ∧ Admissible sixPattern ∧
    (∀ i ∈ sixPattern, i ≤ 324 ∧ 6 ∣ i) ∧ 0 ∈ sixPattern ∧ 324 ∈ sixPattern :=
  ⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel,
   by decide +kernel,by decide +kernel⟩

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem narrowSix : fits33 [5,7,11,13,17] ((List.range 54).map (6*·)) = true := by
  decide +kernel

theorem least_six {H : Finset ℕ} (a : Admissible H) (h : 34 ≤ H.card)
    (d : ∀ i ∈ H, ∀ j ∈ H, 6 ∣ j-i) :
    ∃ i ∈ H, ∃ j ∈ H, 324 ≤ j-i := by
  by_contra! short
  have ne := card_pos.mp (show 0 < H.card by omega)
  have lo := H.min'_mem ne
  have ub := fits33_sound (ps := [5,7,11,13,17]) (U := (List.range 54).map (6*·))
    a lo (fun _ hi => H.min'_le _ hi) (by decide +kernel) (fun j hj => by
      obtain ⟨k,e⟩ := d _ lo j hj
      have z := short _ lo j hj
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),e.symm⟩) narrowSix
  omega

theorem dilate {E : ℕ → Prop} (src : Captures E) {H : Finset ℕ} (card : H.card = 34)
    (adm : Admissible H) {q : ℕ} (pos : 0 < q) :
    Meets (fun x => E (q*x)) H := by
  have size : (H.image (fun x => q*x+0)).card = 34 := by
    rw [card_image_of_injective _ (by
      intro a b e
      simpa using Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel e)),card]
  obtain ⟨x,hx,y,hy,l,r⟩ := src _ size (affine (fun p hp => Or.inr (adm p hp)))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  simp only [add_zero] at l r
  exact ⟨i,hi,j,hj,lt_of_mul_lt_mul_left l (Nat.zero_le _),by simpa only [Nat.mul_sub] using r⟩

theorem cover_six {E : ℕ → Prop} (src : Captures E) {q : ℕ} (pos : 0 < q) :
    ∃ j ∈ Icc 1 54, E (q*(6*j)) := by
  obtain ⟨c,a,r,_⟩ := sixData
  obtain ⟨i,h,j,g,b,t⟩ := dilate src c a pos
  have hi := r i h
  have hj := r j g
  obtain ⟨k,e⟩ := Nat.dvd_sub hj.2 hi.2
  exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,by rw [← e]; exact t⟩

theorem smooth_after (src : LocalScores) {r D : ℕ} (c : Smooth.Fits r D) :
    ∃ d ≤ D, Smooth.Regular r d ∧ After d := by
  obtain ⟨H,s⟩ := c
  obtain ⟨i,h,j,g,l,e⟩ := after_capture src H s.size s.misses
  have z := Smooth.condition s h g l
  exact ⟨_,z.1,z.2,e⟩

#print axioms least_six
#print axioms cover_six
#print axioms smooth_after

end

end PrimeWindows.Gap.Extract
