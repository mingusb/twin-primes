module
public import GapPaperInputs
public import GapRenewalSums

@[expose] public section


/-! Two ways of using the sharper low-threshold estimates. The
continuous and insertion hypotheses are explicit in the two routes. -/
namespace PrimeWindows.Gap.Renewal
open Finset Classical
noncomputable section
open Split Bare Progression

def lowCut : Row := ⟨0.00140741907,0.00111962366,0.00139660189,0.13437747217,0.08531716730⟩
def allowanceRate : ℝ := 0.00001758982
def limitCost : ℝ := 0.000016582467
def fixedRate : ℝ := 0.00001756121
def fixedCost : ℝ := 0.000016555951

theorem low_cap : linear lowCut + linear grid ≤ 128.5241784084 := by
  have v : expense lowCut.v lowCut.p ≤ 0.0801889281 :=
    Real.sqrt_le_iff.mpr (by norm_num [lowCut])
  have u : expense lowCut.u lowCut.q ≤ 0.0569893504 :=
    Real.sqrt_le_iff.mpr (by norm_num [lowCut])
  unfold linear
  linarith only [grid_bound.1,grid_bound.2,v,u]

theorem remainder : penalty lowCut + penalty grid ≤ 8.492635000393 ∧
    debit lowCut + debit grid ≤ 350.685576149416 ∧
    Knots.sourceDen lowCut grid ≤ 0.9553569573174115 := by
  norm_num [lowCut,grid,penalty,debit,Knots.sourceDen,Knots.sourceDebit]

theorem sharp_bounds : 0.95537373454794 ≤ num lowCut grid ∧
    den lowCut grid ≤ 0.95535692998454 := by
  unfold num den
  exact ⟨by linarith only [low_cap,remainder.1],by linarith only [remainder.2.1]⟩

theorem revised_comparison :
    (1+allowanceRate)*den lowCut grid < num lowCut grid ∧
    1.013393385*limitCost+2*Bare.ε < num lowCut grid-den lowCut grid := by
  unfold limitCost allowanceRate Bare.ε
  constructor <;> linarith only [sharp_bounds.1,sharp_bounds.2]

theorem fixed_comparison :
    (1+fixedRate)*Knots.sourceDen lowCut grid < num lowCut grid ∧
    1.013365524*fixedCost+2*Bare.ε < num lowCut grid-Knots.sourceDen lowCut grid := by
  unfold fixedRate fixedCost Bare.ε
  constructor <;> linarith only [sharp_bounds.1,remainder.2.2]

theorem improvements :
    1.21*Knots.rate < allowanceRate ∧ 1.21*Knots.budget < limitCost ∧
    1.21*Knots.originalRate < fixedRate ∧ 1.21*Knots.originalCost < fixedCost ∧
    331.85*limitCost < 0.00550296253 := by
  norm_num [limitCost,allowanceRate,Knots.rate,Knots.budget,fixedRate,fixedCost,
    Knots.originalRate,Knots.originalCost]

theorem force_fixed {H : Finset ℕ} {s : Trial H} (link : Price.Linked s Price.source)
    (p : num lowCut grid - ε ≤ s.prime) (w : s.total ≤ Knots.sourceDen lowCut grid + ε) :
    Price.Forces s fixedCost := by
  intro two
  have c := Price.budget link Price.original two
  linarith only [c,p,w,fixed_comparison.2]

def Supports {H : Finset ℕ} (s : Trial H) (u : ℝ) : Prop :=
  (u = fixedCost ∧ Price.Linked s Price.source ∧ num lowCut grid - ε ≤ s.prime ∧
      s.total ≤ Knots.sourceDen lowCut grid + ε) ∨
  (u = limitCost ∧ Price.Linked s Price.changed ∧
    ∃ P W, ∃ m : Projection.LossData P W, Bounds m lowCut grid ∧
      P-ε ≤ s.prime ∧ s.total ≤ W+ε)

theorem transfer {H : Finset ℕ} {s : Trial H} {u : ℝ} (h : Supports s u) : Price.Forces s u := by
  rcases h with ⟨rfl,l,p,w⟩ | ⟨rfl,l,P,W,m,z,p,w⟩
  · exact force_fixed l p w
  · exact implies_force z l p w revised_comparison.2

theorem all154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    (supply : ∀ k, ∃ x ≥ k, Pool.Necessary x →
      ∃ (s : Trial H) (u : ℝ), Supports s u ∧ Pool.Accept x s u) : RecursWithin 154 := by
  apply Pool.full154 src fit
  intro k
  obtain ⟨x,l,h⟩ := supply k
  refine ⟨x,l,fun c => ?_⟩
  obtain ⟨s,u,f,a⟩ := h c
  exact .inr ⟨s,u,transfer f,a⟩

#print axioms revised_comparison
#print axioms fixed_comparison
#print axioms improvements
#print axioms transfer
#print axioms all154

end
end PrimeWindows.Gap.Renewal
