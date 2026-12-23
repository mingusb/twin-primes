module
public import GapKnotFlow

@[expose] public section


/-! Hold the 98 by 98 matrix at the values in SY. The loss estimates
are unchanged because the signed test and the mask do not depend on a
change of ordinary weight. No new matrix comparison is required. -/
namespace PrimeWindows.Gap.Knots
open Finset Classical
noncomputable section

open Split

def sourceDebit (a : Row) : ℝ :=
  47.41397767397687*a.v + 63.92829712585109*a.u + 48.67273075863209*a.f

def sourceDen (a b : Row) : ℝ :=
  0.955004324912873 + (sourceDebit a+sourceDebit b)/10^6

theorem source_price {W x v u f : ℝ} {a b : Row}
    (ordinary : W ≤ x+47.41397767397687*v+63.92829712585109*u+48.67273075863209*f)
    (c : x ≤ 0.955004324912873)
    (V : 10^6*v ≤ a.v+b.v) (U : 10^6*u ≤ a.u+b.u) (D : 10^6*f ≤ a.f+b.f) :
    W ≤ sourceDen a b := by
  unfold sourceDen sourceDebit
  linarith only [ordinary,c,V,U,D]

def originalRate : ℝ := 0.00001447647
def originalCost : ℝ := 0.000013647827

theorem baseline : sourceDen sharp grid ≤ 0.955359245880078 := by
  norm_num [sourceDen,sourceDebit,sharp,grid]

theorem unmodified {P W : ℝ} (p : num sharp grid ≤ P) (w : W ≤ sourceDen sharp grid) :
    (1+originalRate)*W < P ∧ 1.013365524*originalCost+2*Bare.ε < P-W := by
  unfold originalRate originalCost Bare.ε
  constructor <;> linarith only [p,w,baseline,floor_exact.1]

theorem ablation :
    2.19*0.000006605 < originalRate ∧
    2.19*Bare.Price.cost1 < originalCost ∧
    0.99*(rate-0.000006605) < originalRate-0.000006605 := by
  norm_num [originalRate,originalCost,Bare.Price.cost1,rate]

open Bare Progression

theorem force_source {H : Finset ℕ} {s : Trial H} (link : Price.Linked s Price.source)
    (p : num sharp grid - ε ≤ s.prime) (w : s.total ≤ sourceDen sharp grid + ε) :
    Price.Forces s originalCost := by
  intro two
  have c := Price.budget link Price.original two
  have t := (unmodified le_rfl le_rfl).2
  linarith only [p,w,c,t]

theorem original154 {H : Finset ℕ} (fit : Fit H)
    (have_mass : ∀ b, ∃ s : Trial H, (∀ n ∈ s.s, b < n) ∧ Price.Linked s Price.source ∧
      num sharp grid - ε ≤ s.prime ∧ s.total ≤ sourceDen sharp grid + ε ∧
      paid s ≤ originalCost) : RecursWithin 154 := by
  apply Price.criterion fit (c := originalCost)
  intro b
  obtain ⟨s,h,l,p,w,u⟩ := have_mass b
  exact ⟨s,h,force_source l p w,u⟩

#print axioms source_price
#print axioms baseline
#print axioms unmodified
#print axioms ablation
#print axioms force_source
#print axioms original154

end
end PrimeWindows.Gap.Knots
