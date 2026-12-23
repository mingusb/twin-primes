import GapLabelRate

/-! Pool the disjoint fibres without losing repeated occurrences. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical JointCRT Extract ShiftTest Bands Multi Benchmark Bare
noncomputable section
attribute [local irreducible] entries classSet

def Multiplicity (x M K : ℕ) := ∀ i ∈ entries, K ≤ (witnesses x M i).card

theorem uniform_rate (supply : SampleSupply) (src : LocalScores) (no : ¬RecursWithin 154)
    (M : ℕ) : ∃ d > (0:ℝ), ∃ k, ∀ x ≥ k, ∀ i ∈ entries,
      AtRate d (x+x/3) (witnesses x M i).card := by
  suffices h : ∀ S : Finset Code, S ⊆ entries → ∃ d > (0:ℝ), ∃ k, ∀ x ≥ k, ∀ i ∈ S,
      AtRate d (x+x/3) (witnesses x M i).card from h _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1,one_pos,0,fun _ _ _ h => (notMem_empty _ h).elim⟩
  | @insert i S _ ih =>
    intro sub
    obtain ⟨e,pe,l,g⟩ := ih ((subset_insert i S).trans sub)
    obtain ⟨_,s,H,c,v,w⟩ := data_of (sub (mem_insert_self i S))
    obtain ⟨d,pd,k,f⟩ := abundant supply src no s c v w M
    refine ⟨min d e,lt_min pd pe,k+l,fun x hx j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|h
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left d e) (Nat.cast_nonneg _))
        (f x (by omega))
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right d e) (Nat.cast_nonneg _))
        (g x (by omega) j h)

theorem pooled {x M K : ℕ} (h : Multiplicity x M K) :
    591387840*K ≤ (longer 1 x 1000000).card ∧
    (near M x).card + 591387840*K ≤ (primes x).card := by
  let E := entries.biUnion (witnesses x M)
  have dis : Set.PairwiseDisjoint (entries : Set Code) (witnesses x M) := by
    intro i hi j hj ne
    exact Finset.disjoint_left.mpr fun _ a b => ne (recover
      (data_of hi).1 (data_of hj).1 (mem_filter.mp a).2 (mem_filter.mp b).2)
  have co : 591387840*K ≤ E.card := by
    unfold E
    rw [card_biUnion dis]
    apply (Nat.mul_le_mul_right K many_entries).trans
    simpa using (sum_le_sum h : ∑ _i ∈ entries, K ≤ ∑ i ∈ entries, (witnesses x M i).card)
  have locate (z) (hz : z ∈ E) : ∃ i : Code, Located x M i.1 i.2 z := by
    obtain ⟨i,_,m⟩ := mem_biUnion.mp hz
    exact ⟨i,(mem_filter.mp m).2⟩
  have inside : E ⊆ longer 1 x 1000000 := fun z hz => (locate z hz).choose_spec.1
  refine ⟨co.trans (card_le_card inside),?_⟩
  have prev (z) (hz : z ∈ E) :
      ∃ r ∈ primes x \ near M x, Consecutive r z.1 := by
    obtain ⟨r,hr,g,t⟩ := (locate z hz).choose_spec.2.2.2.2
    refine ⟨r,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,g.1⟩,?_⟩,g⟩
    intro t'
    obtain ⟨_,_,y,l,u,v⟩ := mem_filter.mp t'
    exact g.2.2.2 y l (by omega) v
  choose! r w using prev
  have rinj : Set.InjOn r (E : Set Event) := by
    intro i hi j hj e
    have p := (w i hi).2
    rw [e] at p
    exact start_unique (inside hi) (inside hj) (unique_next p (w j hj).2)
  have v : E.card ≤ (primes x \ near M x).card :=
    card_le_card_of_injOn r (fun i hi => (w i hi).1) rinj
  have sub : near M x ⊆ primes x := by
    intro n hn
    obtain ⟨m,r,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨m,r⟩
  rw [card_sdiff_of_subset sub] at v
  have := card_le_card sub
  omega

#print axioms uniform_rate
#print axioms pooled
end
end PrimeWindows.Gap.Progression.Right
