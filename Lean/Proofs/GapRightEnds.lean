module
public import GapAssigned

@[expose] public section


/-! A 33-position cluster and its distant right endpoint. Every allowed
choice at p forces a different right residue in the block of distances. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

def free (H : Finset ℕ) (p : ℕ) := (range p).filter (good H p)

theorem free_count (p : ℕ) (H : Finset ℕ) :
    p ≤ (free H p).card + H.card := by
  induction H using Finset.induction_on with
  | empty =>
    have t : free ∅ p = range p := by ext r; simp [free,good]
    rw [t,card_range,card_empty,add_zero]
  | @insert a s ne ih =>
    let Z := (range p).filter fun i => p ∣ i+a
    have u : Z.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨a1,d1⟩ := mem_filter.mp hi
      obtain ⟨a2,d2⟩ := mem_filter.mp hj
      have e : i%p = j%p :=
        Nat.ModEq.add_right_cancel' a (d1.modEq_zero_nat.trans d2.modEq_zero_nat.symm)
      rwa [Nat.mod_eq_of_lt (mem_range.mp a1),Nat.mod_eq_of_lt (mem_range.mp a2)] at e
    have ss : free s p ⊆ free (insert a s) p ∪ Z := by
      intro i hi
      obtain ⟨e,g⟩ := mem_filter.mp hi
      by_cases b : p ∣ i+a
      · exact mem_union_right _ (mem_filter.mpr ⟨e,b⟩)
      apply mem_union_left
      refine mem_filter.mpr ⟨e,fun h mh => ?_⟩
      rcases mem_insert.mp mh with rfl|m
      · exact b
      exact g _ m
    have v := (card_le_card ss).trans (card_union_le _ _)
    rw [card_insert_of_notMem ne]
    omega

def endings (m p x b : ℕ) :=
  (((inWindow m x (b+156)).filter fun z => b < z.2).image fun z => (z.1+z.2)%p)

theorem one_clock (src : LocalScores) (no : ¬RecursWithin 154)
    {p m b d : ℕ} (pr : p.Prime) (pos : 0 < m) (low : d ≤ 154)
    {U : Finset ℕ} (card : U.card = 33) (fits : ∀ u ∈ U, u ≤ d)
    (adm : Admissible (insert (b+2+d) U)) {a : ℕ} (r : good (insert (b+2+d) U) p a) :
    ∃ k, ∀ x ≥ k, (a+(b+2+d))%p ∈ endings m p x b := by
  let H := insert (b+2+d) U
  have nz : b+2+d ∉ U := fun h => by have := fits _ h; omega
  have hc : H.card = 34 := by unfold H; rw [card_insert_of_notMem nz,card]
  have fit : ∀ h ∈ H, h ≤ b+156+p := by
    intro h mh
    rcases mem_insert.mp mh with e | h
    · omega
    have := fits _ h
    omega
  obtain ⟨k,w⟩ := right_residue src hc adm fit pr (by omega) r (mul_pos (by decide : 0<2) pos)
  obtain ⟨l,e⟩ := separation no
  refine ⟨k+l+2*m*(b+156+p),fun x hx => ?_⟩
  obtain ⟨n,win,tag,i,hi,j,hj,lt,g⟩ := w x (by omega)
  have wi := delay win (fit i hi) (by omega)
  have left := wi.1
  have top := (Nat.le_mul_of_pos_left _ pos).trans_lt wi.2
  have jump := e _ _ (by omega) g.2.2.1 g.1 g.2.1
  have je : j = b+2+d := by
    rcases mem_insert.mp hj with rfl|q
    · rfl
    have := fits _ q
    omega
  have se : i ∈ U := (mem_insert.mp hi).resolve_left (by omega)
  have il := fits i se
  have eq : n+i+(j-i) = n+j := by omega
  refine mem_image.mpr ⟨(n+i,j-i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ioc.mpr (by dsimp; omega),mem_Icc.mpr (by dsimp; omega)⟩,?_⟩,
    wi⟩,by dsimp; omega⟩,?_⟩
  · change Consecutive (n+i) (n+i+(j-i))
    rwa [eq]
  change (n+i+(j-i))%p = _
  rw [eq,je]
  exact tag.add_right _

theorem every_clock (src : LocalScores) (no : ¬RecursWithin 154)
    {p m b : ℕ} (pr : p.Prime) (pos : 0 < m) (even : b%2 = 0) :
    ∃ k, ∀ x ≥ k, p-34 ≤ (endings m p x b).card := by
  obtain ⟨E,w,ok⟩ := impossible_sound (x := b+2) guard_check
  obtain ⟨U,d,low,card,fits,ext⟩ := extensions E w
  let H := insert (b+2+d) U
  have a : Admissible H := ext (b+2) (by omega) ok
  let A := free H p
  have aux (F : Finset ℕ) (sub : F ⊆ A) :
      ∃ k, ∀ x ≥ k, ∀ r ∈ F, (r+(b+2+d))%p ∈ endings m p x b := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert r S _ ih =>
      obtain ⟨u,hu⟩ := ih (fun _ z => sub (mem_insert_of_mem z))
      obtain ⟨v,hv⟩ := one_clock src no pr pos low card fits a
        (mem_filter.mp (sub (mem_insert_self r S))).2
      refine ⟨u+v,fun x hx s hs => ?_⟩
      rcases mem_insert.mp hs with rfl|m
      · exact hv x (by omega)
      exact hu x (by omega) s m
  obtain ⟨k,h⟩ := aux A (Subset.refl _)
  have inj : Set.InjOn (fun z => (z+(b+2+d))%p) (↑A : Set ℕ) := by
    intro i hi j hj c
    have l := mem_range.mp (mem_filter.mp hi).1
    have r := mem_range.mp (mem_filter.mp hj).1
    have v : i%p = j%p := Nat.ModEq.add_right_cancel' (b+2+d) c
    rwa [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] at v
  have t : H.card ≤ 34 := (card_insert_le ..).trans (by omega)
  have f : p ≤ A.card + H.card := free_count p H
  refine ⟨k,fun x hx => ?_⟩
  have g : A.image (fun z => (z+(b+2+d))%p) ⊆ endings m p x b :=
    image_subset_iff.mpr (h x hx)
  have q := card_le_card g
  rw [card_image_of_injOn inj] at q
  omega

#print axioms one_clock
#print axioms every_clock

end
end PrimeWindows.Gap.Progression.Bands
