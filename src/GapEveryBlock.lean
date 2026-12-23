import GapCoverRows

/-! Count the new sizes beyond any even cutoff. The theorem with a
variable cutoff applies to any independently improved initial count. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

theorem monotone_spectrum : Monotone spectrum := by
  intro d e le g h
  obtain ⟨m,o⟩ := mem_filter.mp h
  obtain ⟨l,r⟩ := mem_Icc.mp m
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,r.trans le⟩,o⟩

theorem one_more (src : LocalScores) (no : ¬ RecursWithin 154)
    (b : ℕ) (even : b%2 = 0) : (spectrum b).card < (spectrum (b+156)).card := by
  obtain ⟨g,mg,hi⟩ := every_block src no (by omega : 0 < b+2) (by omega)
  apply card_lt_card
  refine ⟨monotone_spectrum (by omega),fun sub => ?_⟩
  have m : g ∈ spectrum (b+156) := by rwa [show b+156 = b+2+154 by omega]
  have le := (mem_Icc.mp (mem_filter.mp (sub m)).1).2
  omega

theorem extend_count (src : LocalScores) (no : ¬ RecursWithin 154)
    {b c : ℕ} (even : b%2 = 0) (seed : c ≤ (spectrum b).card)
    (D : ℕ) (le : b ≤ D) : c + (D-b)/156 ≤ (spectrum D).card := by
  have step (k : ℕ) : c+k ≤ (spectrum (b+156*k)).card := by
    induction k with
    | zero => simpa using seed
    | succ k ih =>
      have h := one_more src no (b+156*k) (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc b]
      omega
  exact (step ((D-b)/156)).trans (card_le_card (monotone_spectrum (by omega)))

theorem all_sizes (src : LocalScores) (no : ¬ RecursWithin 154)
    {D : ℕ} (h : 208 ≤ D) : 6 + (D-208)/156 ≤ (spectrum D).card := by
  have first := (sixBy208 src.dhl).resolve_left no
  exact extend_count src no (by decide : 208%2 = 0) first D h

theorem at_one_million (src : LocalScores) :
    RecursWithin 154 ∨ 6414 ≤ (spectrum 1000000).card := by
  by_cases h : RecursWithin 154
  · exact .inl h
  exact .inr (all_sizes src h (by decide : 208 ≤ 1000000))

def UniformWidth (w : ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → x%2 = 0 → ∃ g, x ≤ g ∧ g ≤ x+w ∧ OftenGap g

theorem sharp_width (src : LocalScores) (no : ¬RecursWithin 154) (w : ℕ) :
    UniformWidth w ↔ 154 ≤ w := by
  constructor
  · intro h
    obtain ⟨g,_,u,hg⟩ := h 2 (by decide) (by decide)
    obtain ⟨b,hb⟩ := separation no
    obtain ⟨p,hp,q,pair,eq⟩ := hg b
    have minGap := hb _ _ hp pair.2.2.1 pair.1 pair.2.1
    omega
  intro h x pos even
  obtain ⟨g,mg,l⟩ := every_block src no pos even
  obtain ⟨m,recurs⟩ := mem_filter.mp mg
  exact ⟨g,l,(mem_Icc.mp m).2.trans (by omega),recurs⟩

theorem one_empty_block (src : LocalScores)
    {x : ℕ} (pos : 0 < x) (even : x%2 = 0)
    (absent : ∀ g, x ≤ g → g ≤ x+154 → ¬OftenGap g) : RecursWithin 154 := by
  by_contra no
  obtain ⟨g,l,u,h⟩ := (sharp_width src no 154).mpr le_rfl x pos even
  exact absent g l u h

#print axioms extend_count
#print axioms all_sizes
#print axioms at_one_million
#print axioms sharp_width
#print axioms one_empty_block


end
end PrimeWindows.Gap.Progression
