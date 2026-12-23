module
public import TriadFibres

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular.Triad
open Finset Classical
noncomputable section
set_option maxHeartbeats 900000

def clash (X U V : Finset ℕ) (y : ℕ) :=
  X.filter fun x => x ∉ U ∧ x ≤ y ∧ y-x ∈ V

def SafePair (I F : Finset ℕ) (r : Z3) : Prop :=
  ∀ A ⊆ part I 0 ∪ part I r, ¬ Meets (· ∈ F) A → A.card ≤ 97

theorem new_pair {F I C : Finset ℕ} {r : Z3} {y : ℕ}
    (c : C ⊆ part I r) (ym : y ∈ part I 0) (ny : y ∉ part F 0)
    (avoid : ∀ x ∈ C, x ∉ part F r ∧ x ∉ (part F r).image (y+·) ∧
      x ∉ clash (part I r) (part F r) (part F (-r)) y)
    (inside : ¬Meets (· ∈ part F 0) C) :
    ¬Meets (· ∈ F) (insert 0 (insert y C)) := by
  have yz := (mem_part.mp ym).2
  rintro ⟨i,h,j,k,lt,d⟩
  have k' : j ∈ insert y C := (mem_insert.mp k).resolve_left (by omega)
  rcases mem_insert.mp h with h|h
  · subst i
    rw [Nat.sub_zero] at d
    rcases mem_insert.mp k' with e|e
    · exact ny (mem_part.mpr ⟨e ▸ d,yz⟩)
    exact (avoid j e).1 (mem_part.mpr ⟨d,(mem_part.mp (c e)).2⟩)
  rcases mem_insert.mp h with e|mi
  · subst i
    have mj := (mem_insert.mp k').resolve_left (by omega)
    have cast : ((j-y:ℕ):Z3) = r := by
      rw [Nat.cast_sub lt.le, yz,sub_zero,(mem_part.mp (c mj)).2]
    exact (avoid j mj).2.1 (mem_image.mpr
      ⟨j-y,mem_part.mpr ⟨d,cast⟩,Nat.add_sub_of_le lt.le⟩)
  rcases mem_insert.mp k' with e|mj
  · subst j
    have cast : ((y-i:ℕ):Z3) = -r := by
      rw [Nat.cast_sub lt.le, yz,zero_sub,(mem_part.mp (c mi)).2]
    exact (avoid i mi).2.2 (mem_filter.mpr
      ⟨c mi,(avoid i mi).1,lt.le,mem_part.mpr ⟨d,cast⟩⟩)
  have cast : ((j-i:ℕ):Z3) = 0 := by
    rw [Nat.cast_sub lt.le, (mem_part.mp (c mi)).2, (mem_part.mp (c mj)).2, sub_self]
  exact inside ⟨i,mi,j,mj,lt,mem_part.mpr ⟨d,cast⟩⟩

theorem two_anchors {F I : Finset ℕ} {r : Z3} {y : ℕ}
    (hr : r ≠ 0) (zi : 0 ∈ I) (zf : 0 ∈ F) (safe : SafePair I F r)
    (ym : y ∈ part I 0) (ny : y ∉ part F 0) :
    (part I r).card ≤ 2*(part F r).card +
       (clash (part I r) (part F r) (part F (-r)) y).card + 95 * (part F 0).card := by
  have zero : 0 ∈ part F 0 := mem_part.mpr ⟨zf,Nat.cast_zero⟩
  have pos : 0 ≠ y := fun e => ny (e ▸ zero)
  obtain ⟨C,c,avoid,inside,limit⟩ := refill (X := part I r)
    (K := clash (part I r) (part F r) (part F (-r)) y) (U := part F r) y zero
  have sub : insert 0 (insert y C) ⊆ part I 0 ∪ part I r :=
    insert_subset (mem_union_left _ (mem_part.mpr ⟨zi,Nat.cast_zero⟩))
      (insert_subset (mem_union_left _ ym) (c.trans subset_union_right))
  have cap := safe _ sub (new_pair c ym ny avoid inside)
  have z : 0 ∉ C := by
    intro h
    exact hr ((mem_part.mp (c h)).2.symm.trans Nat.cast_zero)
  have n : y ∉ C := fun m => hr ((mem_part.mp (c m)).2.symm.trans (mem_part.mp ym).2)
  rw [card_insert_of_notMem (show 0 ∉ insert y C by simpa using And.intro pos z),
    card_insert_of_notMem n] at cap
  exact limit.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)


end
end PrimeWindows.Gap.Extract.Modular.Triad
