import GapRightFlow

/-! Recover the distinct labels from *observed* consecutive prime
pairs. Subdividing an interval cannot manufacture additional labels.
A label uses a fixed gap block and a translation class modulo 73·31#. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section
open Multi Benchmark

attribute [local irreducible] entries classSet

def index (z : Event) := (z.2-157)/156
def readClass (z : Event) := (z.1+z.2 - tip (index z))%modulus mods
def labelOf (z : Event) : Code := ⟨readClass z,index z⟩

theorem read_back {x M : ℕ} (late : 1000000 ≤ x)
    {c : Code} {z : Event} (small : c.1 < modulus mods)
    (h : Located x M c.1 c.2 z) : labelOf z = c := by
  obtain ⟨a,i⟩ := c
  change Located x M a i z at h
  obtain ⟨l,v,u,m,_⟩ := h
  have il : index z = i := by
    unfold tip at v u
    unfold index
    omega
  have hi := (longer_facts l).2
  have lo := (mem_Ioc.mp (facts (mem_filter.mp (mem_filter.mp l).1).1).1).1
  have w : tip i ≤ z.1+z.2 := by omega
  have r : (z.1+z.2-tip i)%modulus mods = a%modulus mods :=
    Nat.ModEq.add_right_cancel' (tip i) (by rw [Nat.sub_add_cancel w];exact m)
  change a < modulus mods at small
  unfold labelOf readClass
  rw [il,r,Nat.mod_eq_of_lt small]

def labelsSeen (x : ℕ) := (longer 1 x 1000000).image labelOf
def blocksAt (x a : ℕ) :=
  (range 6409).filter fun i => (⟨a,i⟩ : Code) ∈ labelsSeen x

theorem labels_cover (src : LocalScores) (no : ¬RecursWithin 154) :
    ∃ k, ∀ x ≥ k, entries ⊆ labelsSeen x := by
  have serve (c : Code) (h : c ∈ entries) : ∃ k, ∀ x ≥ k, Covered x 1000000 c := by
    obtain ⟨_,i,H,z,v,w⟩ := data_of h
    exact placed src no i z v w 1000000
  obtain ⟨k,t⟩ := common entries (P := fun c x => Covered x 1000000 c) serve
  refine ⟨k+1000000,fun x hx c hc => ?_⟩
  obtain ⟨z,j⟩ := t x (by omega) c hc
  exact mem_image.mpr ⟨z,j.1,read_back (by omega) (data_of hc).1 j⟩

theorem class_blocks {x : ℕ} (h : entries ⊆ labelsSeen x) {a : ℕ} (m : a ∈ classSet) :
    3084 ≤ (blocksAt x a).card := by
  suffices tickets a ⊆ blocksAt x a from (keep (a+312)).trans (card_le_card this)
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,h (by rw [entries];exact mem_sigma.mpr ⟨m,hi⟩)⟩

theorem distinct (src : LocalScores) (no : ¬RecursWithin 154) :
    ∃ k, ∀ x ≥ k, 591387840 ≤ (labelsSeen x).card ∧
      ∀ a ∈ classSet, 3084 ≤ (blocksAt x a).card := by
  obtain ⟨b,q⟩ := labels_cover src no
  exact ⟨b,fun x hx => ⟨many_entries.trans (card_le_card (q x hx)),
    fun _ m => class_blocks (q x hx) m⟩⟩

#print axioms distinct

end
end PrimeWindows.Gap.Progression.Right
