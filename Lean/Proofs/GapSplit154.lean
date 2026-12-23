module
public import GapSplitScore
public import GapFlexible154

@[expose] public section


/-! An allowance for the unmasked sum, and the route from simultaneous
arithmetic observations to a gap of 154. The existence of the required
allowance on arbitrarily late bands remains an explicit premise. -/
namespace PrimeWindows.Gap.Split
open Finset Classical
noncomputable section

open Progression Bare Bare.Price

def cost : ℝ := 0.000012019079

theorem floor {H : Finset ℕ} {s : Trial H} (link : Linked s Bare.Price.changed)
    {P W : ℝ} {m : Projection.LossData P W} (masses : Parts m low grid)
    (p : P - ε ≤ s.prime) (w : s.total ≤ W+ε) : Forces s cost := by
  intro two
  have h := budget link revised two
  obtain ⟨a,b⟩ := ends masses
  unfold ε at p w
  unfold cost
  linarith only [h,p,w,a,b]

theorem gain : 1.0259 * cost2 < cost ∧ 1.925 * cost1 < cost ∧
    1.0259*(0.0000124261:ℝ) < 0.00001274917 := by
  norm_num [cost1,cost2,cost]

theorem from_classes (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    {P W : ℝ} {m : Projection.LossData P W} (masses : Parts m low grid)
    (supply : ∀ k, ∃ x ≥ k, ∃ s : Trial H, Linked s Bare.Price.changed ∧
      P - ε ≤ s.prime ∧ s.total ≤ W+ε ∧
      Nonempty (Ledger.Allow x 200560490130 1000000 16121 s cost)) :
    RecursWithin 154 := by
  refine Ledger.shared154 fit (by decide : 156 ≤ 1000000)
    (p := 200560490130) (N := 16121) (c := cost)
    (fun no => Ledger.joint31 src no (by decide)) ?_
  intro k
  obtain ⟨x,hx,s,l,p,w,a⟩ := supply k
  exact ⟨x,hx,s,floor l masses p w,a⟩

#print axioms floor
#print axioms gain
#print axioms from_classes

end
end PrimeWindows.Gap.Split
