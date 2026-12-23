module
public import GapBareTail

@[expose] public section


/-! To test a gap of 154 it is sufficient to price one unmasked
square on consecutive endpoints of distance 156. No inequality
between the sizes of two distinct score functions is assumed. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

def paid {H : Finset ℕ} (z : Trial H) :=
  energy (z.s.filter fun n => Consecutive n (n+156)) z.ρ z.y

theorem restrict_mass {H : Finset ℕ} (z : Trial H) (fit : Fit H)
    {b : ℕ} (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : ∀ n ∈ z.s, b < n) : z.pairMass ≤ paid z := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i h
    obtain ⟨a,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,endpoints fit apart (late _ a) v⟩
  exact fun _ h _ => mul_nonneg (z.measure _ (mem_filter.mp h).1) (sq_nonneg _)

theorem energy154 {H : Finset ℕ} (fit : Fit H)
    (supply : ∀ b, ∃ z : Trial H, (∀ n ∈ z.s, b < n) ∧
      z.Moments 0.9553671275858655 0.95536081653125 0.000003194 ∧ paid z ≤ baseMass) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨z,late,ref,cost⟩ := supply b
  have low := z.baseline (fun n m => two_or_less fit (late n m) hb) ref
  exact low.not_ge ((restrict_mass z fit hb late).trans cost)

theorem improved154 {H : Finset ℕ} (fit : Fit H) {P D : ℝ} (m : Projection.LossData P D)
    (supply : ∀ b, ∃ z : Trial H, (∀ n ∈ z.s, b < n) ∧
      z.Moments P D m.full.h.v ∧ paid z ≤ newMass) : RecursWithin 154 := by
  by_contra no
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨z,late,ref,cost⟩ := supply b
  exact (z.cheap154 m fit hb late ref).not_ge cost

#print axioms energy154
#print axioms improved154
end
end PrimeWindows.Gap.Bare
