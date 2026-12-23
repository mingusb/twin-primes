import GapBlockLabels

/-! Two routes from missing labels to a recurring small gap. A
failure on a bounded collection of test intervals is insufficient. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section
open Multi Benchmark Pool
attribute [local irreducible] entries classSet

theorem missing_label (src : LocalScores)
    (witness : ∀ k, ∃ x ≥ k, ∃ t ∈ entries, t ∉ labelsSeen x) : RecursWithin 154 := by
  by_contra no
  obtain ⟨k,h⟩ := labels_cover src no
  obtain ⟨x,hx,c,m,v⟩ := witness k
  exact v (h x hx m)

theorem missing_class (src : LocalScores)
    (witness : ∀ k, ∃ x ≥ k, ∃ a ∈ classSet, (blocksAt x a).card < 3084) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨k,h⟩ := distinct src no
  obtain ⟨x,hx,a,m,v⟩ := witness k
  exact Nat.not_lt_of_ge ((h x hx).2 a m) v

theorem common154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    (p : Policy) {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε)
    (supply : ∀ k, ∃ x ≥ k, Measured p δ ε x → entries ⊆ labelsSeen x →
      (∃ v : Table x, 0 < v.twins.lo) ∨
      ∃ (s : Bare.Trial H) (u : ℝ), Renewal.Supports s u ∧ Accept x s u) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨b,h⟩ := labels_cover src no
  apply no
  apply final154 src fit p d e
  intro k
  obtain ⟨x,hx,u⟩ := supply (b+k)
  exact ⟨x,by omega,fun m => u m (h x (by omega))⟩

#print axioms missing_label
#print axioms missing_class
#print axioms common154

end
end PrimeWindows.Gap.Progression.Right
