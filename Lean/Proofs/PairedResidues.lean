module
public import PairedShifts

@[expose] public section


/-! Count the four families of forced shifts without crediting the same
shift twice. For each nonzero residue r modulo 3, a multiple of d has
residue r exactly once in every three consecutive multiples. -/
namespace PrimeWindows.Gap.Extract.Modular.Triad
open Finset Classical
noncomputable section
set_option maxHeartbeats 1800000

def grid (d a : ℕ) (r : Z3) := (part (Ioc 0 a) r).filter fun i => d ∣ i

theorem at_grid {i d a : ℕ} {r : Z3} :
    i ∈ grid d a r ↔ ((0 < i ∧ i ≤ a) ∧ (i:Z3)=r) ∧ d ∣ i := by
  simp only [grid,mem_filter,mem_part,mem_Ioc]

theorem grid_bounds {d a : ℕ} {r : Z3} (unit : ¬ 3 ∣ d) (nz : r ≠ 0) :
    (a/d+1)/3 ≤ (grid d a r).card ∧ (grid d a r).card ≤ (a/d+2)/3 := by
  have pos : 0 < d := Nat.pos_of_ne_zero fun h => unit (h ▸ dvd_zero _)
  have nd : (d:Z3) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using unit
  obtain ⟨s,hs,top,hsr⟩ : ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ∧ (d:Z3)*s=r := by
    have y : ∀ u v : Z3, u ≠ 0 → v ≠ 0 → u*1=v ∨ u*2=v := by decide
    rcases y _ _ nd nz with h|h
    · exact ⟨1,by decide,by decide,by simpa using h⟩
    · exact ⟨2,by decide,by decide,by simpa using h⟩
  let f := fun i : ℕ => d*(3*i+s)
  have inj : Function.Injective f := by
    intro x y h
    have := Nat.eq_of_mul_eq_mul_left pos h
    omega
  constructor
  · have sub : (range ((a/d+1)/3)).image f ⊆ grid d a r := by
      intro z hz
      obtain ⟨i,m,rfl⟩ := mem_image.mp hz
      have il := mem_range.mp m
      refine at_grid.mpr ⟨⟨⟨Nat.mul_pos pos (by omega),?_⟩,?_⟩,dvd_mul_right d _⟩
      · rw [show f i = d*(3*i+s) from rfl,Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le pos).mp (by omega)
      · unfold f
        rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,hsr]
    simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub
  · have sub : grid d a r ⊆ (range ((a/d+2)/3)).image f := by
      intro z hz
      obtain ⟨⟨⟨_,bound⟩,eq⟩,j,rfl⟩ := at_grid.mp hz
      rw [Nat.cast_mul] at eq
      have jj : (j:Z3) = s := mul_left_cancel₀ nd (eq.trans hsr.symm)
      have mod : j%3=s := by
        simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show s < 3 by omega)] using
          congrArg ZMod.val jj
      have k : j ≤ a/d := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
      refine mem_image.mpr ⟨j/3,mem_range.mpr (by omega),?_⟩
      exact congrArg (d*·) (show 3*(j/3)+s=j by omega)
    simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub

theorem overlap {d e a b : ℕ} {r : Z3} :
    grid d a r ∩ grid e b r ⊆ grid (d.lcm e) a r := by
  intro x h
  obtain ⟨i,j⟩ := mem_inter.mp h
  exact at_grid.mpr ⟨(at_grid.mp i).1,Nat.lcm_dvd (at_grid.mp i).2 (at_grid.mp j).2⟩

def bins (a b : ℕ) :=
  (a/77+1)/3 + (a/455+1)/3 + (a/715+1)/3 + (b/385+1)/3 -
    (2*((a/5005+2)/3) + (a/385+2)/3)

theorem distinct {a b : ℕ} {r : Z3} (nz : r ≠ 0) :
    bins a b ≤ ((grid 77 a r ∪ grid 455 a r ∪ grid 715 a r) ∪ grid 385 b r).card := by
  let S := grid 77 a r ∪ grid 455 a r ∪ grid 715 a r
  have x : grid 77 a r ∩ grid 455 a r ⊆ grid 5005 a r := overlap
  have y : (grid 77 a r ∪ grid 455 a r) ∩ grid 715 a r ⊆ grid 5005 a r := by
    rw [union_inter_distrib_right]
    exact union_subset overlap overlap
  have z : S ∩ grid 385 b r ⊆ grid 385 a r := by
    intro i h
    obtain ⟨p,q⟩ := mem_inter.mp h
    refine at_grid.mpr ⟨?_,(at_grid.mp q).2⟩
    rcases mem_union.mp p with p|p
    · rcases mem_union.mp p with p|p <;> exact (at_grid.mp p).1
    exact (at_grid.mp p).1
  have a1 := (grid_bounds (d:=77) (a:=a) (by decide) nz).1
  have a2 := (grid_bounds (d:=455) (a:=a) (by decide) nz).1
  have a3 := (grid_bounds (d:=715) (a:=a) (by decide) nz).1
  have a4 := (grid_bounds (d:=385) (a:=b) (by decide) nz).1
  have cap := (grid_bounds (d:=5005) (a:=a) (by decide) nz).2
  have b1 := (card_le_card x).trans cap
  have b2 := (card_le_card y).trans cap
  have b3 := (card_le_card z).trans (grid_bounds (by decide) nz).2
  have p := card_union_add_card_inter (grid 77 a r) (grid 455 a r)
  have q := card_union_add_card_inter (grid 77 a r ∪ grid 455 a r) (grid 715 a r)
  have s := card_union_add_card_inter S (grid 385 b r)
  unfold S at b3 s
  unfold bins
  omega

theorem occupied {E : ℕ → Prop} (input : Counts.MeetsAll 50 E)
    {L m : ℕ} (small : (allowed E L).card ≤ m) (room : 141*m ≤ L/2)
    {r : Z3} (nz : r ≠ 0) :
    bins (L/2-141*m) (L/2-138*m) ≤ (part (allowed E L) r).card := by
  apply (distinct nz).trans
  apply card_le_card
  have nd (i : ℕ) (h : (i:Z3)=r) : ¬3 ∣ i :=
    fun q => nz (h.symm.trans ((ZMod.natCast_eq_zero_iff i 3).mpr q))
  refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
  · intro i h
    obtain ⟨⟨⟨_,le⟩,z⟩,dv⟩ := at_grid.mp h
    exact mem_part.mpr ⟨shift77 input (nd i z) dv (by omega),z⟩
  · intro i h
    obtain ⟨⟨⟨_,le⟩,z⟩,dv⟩ := at_grid.mp h
    exact mem_part.mpr ⟨shift455 input (nd i z) dv (by omega),z⟩
  · intro i h
    obtain ⟨⟨⟨_,le⟩,z⟩,dv⟩ := at_grid.mp h
    exact mem_part.mpr ⟨shift715 input (nd i z) dv (by omega),z⟩
  · intro i h
    obtain ⟨⟨⟨_,le⟩,z⟩,dv⟩ := at_grid.mp h
    exact mem_part.mpr ⟨shift385 input (nd i z) dv (by omega),z⟩


end
end PrimeWindows.Gap.Extract.Modular.Triad
