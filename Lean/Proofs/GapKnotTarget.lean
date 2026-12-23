module
public import GapKnotSums

@[expose] public section


/-! The same full profiles, support, charges and insertion estimates.
Only the small-threshold envelope has changed. -/
namespace PrimeWindows.Gap.Knots
open Finset Classical
noncomputable section

open Split

def sharp : Row := ⟨0.01392079908,0.01121541628,0.02296610701,0.13437747217,0.08531716730⟩
def rate : ℝ := 0.00001452609
def budget : ℝ := 0.00001369423

theorem linear_cost : linear sharp + linear grid ≤ 129.1149507658 := by
  have v : expense sharp.v sharp.p ≤ 0.2521940144 :=
    Real.sqrt_le_iff.mpr (by norm_num [sharp])
  have u : expense sharp.u sharp.q ≤ 0.1803704428 :=
    Real.sqrt_le_iff.mpr (by norm_num [sharp])
  unfold linear
  linarith only [grid_bound.1,grid_bound.2,v,u]

theorem price : penalty sharp + penalty grid ≤ 8.560292398458 ∧
    debit sharp + debit grid ≤ 352.954067556976 := by
  norm_num [sharp, grid, penalty, debit]

theorem floor_exact : 0.95537307611819 ≤ num sharp grid ∧ den sharp grid ≤ 0.95535919847594 := by
  unfold num den
  exact ⟨by linarith only [linear_cost,price.1],by linarith only [price.2]⟩

theorem comparison : (1+rate)*den sharp grid < num sharp grid ∧
    1.013393385*budget+2*Bare.ε < num sharp grid-den sharp grid := by
  unfold budget rate Bare.ε
  constructor <;> linarith only [floor_exact.1,floor_exact.2]

theorem gain : 1.139*Split.cost < budget ∧ 2.198*Bare.Price.cost1 < budget ∧
    401.84*budget < 0.00550296253 ∧ 1.139*0.00001274917 < rate := by
  norm_num [budget,rate,Split.cost,Bare.Price.cost1]

theorem target {P W : ℝ} {m : Projection.LossData P W} (z : Bounds m sharp grid) :
    (1+rate)*W < P :=
  implies_margin z (by norm_num [rate]) comparison.1

open Progression Bare

theorem by_starts (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    {P W : ℝ} {m : Projection.LossData P W} (z : Bounds m sharp grid)
    (supply : ∀ k, ∃ x ≥ k, ∃ s : Trial H, Price.Linked s Price.changed ∧
      P - ε ≤ s.prime ∧ s.total ≤ W+ε ∧
      Nonempty (Ledger.Allow x 200560490130 1000000 16121 s budget)) :
    RecursWithin 154 := by
  refine Ledger.shared154 fit (by decide : 156 ≤ 1000000)
    (p := 200560490130) (N := 16121) (c := budget)
    (fun no => Ledger.joint31 src no (by decide)) ?_
  intro k
  obtain ⟨x,hx,s,l,p,w,a⟩ := supply k
  exact ⟨x,hx,s,implies_force z l p w comparison.2,a⟩

#print axioms linear_cost
#print axioms price
#print axioms floor_exact
#print axioms comparison
#print axioms gain
#print axioms target
#print axioms by_starts

end
end PrimeWindows.Gap.Knots
