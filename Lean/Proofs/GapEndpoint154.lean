module
public import GapBareLedger
public import GapEndpointMass

@[expose] public section


/-! Feed a single upper estimate or an entire table of compatible
estimates into the two endpoint inequalities. The bound is on the
unrestricted square and no second moment of a discarded piece is needed. -/
namespace PrimeWindows.Gap.Bare.Price
open Finset Classical Progression
noncomputable section
open Multi SieveKit ShiftTransfer ShiftTest Benchmark

def Forces {H : Finset ℕ} (s : Trial H) (c : ℝ) : Prop :=
  (∀ n ∈ s.s, (hits H n).card ≤ 2) → c < s.pairMass

theorem criterion {H : Finset ℕ} (fit : Fit H) {c : ℝ}
    (supply : ∀ b, ∃ s : Trial H, (∀ n ∈ s.s, b < n) ∧ Forces s c ∧ paid s ≤ c) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨s,late,low,cost⟩ := supply b
  exact (low (fun n h => two_or_less fit (late n h) hb)).not_ge
    ((restrict_mass s fit hb late).trans cost)

theorem source154 {H : Finset ℕ} (fit : Fit H)
    (supply : ∀ b, ∃ s : Trial H, (∀ n ∈ s.s, b < n) ∧ Linked s source ∧
      0.9553671275858655 - ε ≤ s.prime ∧ s.total ≤ 0.95536081653125 + ε ∧
      paid s ≤ cost1) : RecursWithin 154 := by
  apply criterion fit (c := cost1)
  intro b
  obtain ⟨s,l,t,p,w,v⟩ := supply b
  exact ⟨s,l,fun h => old_floor t h p w,v⟩

theorem changed154 {H : Finset ℕ} (fit : Fit H) {P W : ℝ} (m : Projection.LossData P W)
    (supply : ∀ b, ∃ s : Trial H, (∀ n ∈ s.s, b < n) ∧ Linked s changed ∧
      P - ε ≤ s.prime ∧ s.total ≤ W+ε ∧ paid s ≤ cost2) : RecursWithin 154 := by
  apply criterion fit (c := cost2)
  intro b
  obtain ⟨s,l,t,p,w,v⟩ := supply b
  exact ⟨s,l,fun h => new_floor t h m p w,v⟩

theorem shared154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    {p D : ℕ} (hp : p.Prime) (big : 73 ≤ p) (le : 208 ≤ D) {c : ℝ}
    (supply : ∀ k, ∃ x ≥ k, ∃ s : Trial H, Forces s c ∧ Nonempty (Permit x p D s c)) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := jointly src no (by decide : 0 < 1) hp big le
  apply no
  apply criterion fit (c := c)
  intro b
  obtain ⟨x,hx,s,t,⟨r⟩⟩ := supply (a+b+3)
  refine ⟨s,?_,t,r.sound (by omega) (by omega) (ha x (by omega))⟩
  intro n hn
  have h := (inside.mp (r.sub hn)).1
  omega

#print axioms criterion
#print axioms source154
#print axioms changed154
#print axioms shared154
end
end PrimeWindows.Gap.Bare.Price
