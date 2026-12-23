module
public import Strip.SurvivorAP
public import Strip.SurvivorMain

@[expose] public section


/-! The AP error for p - 2 with p prime. We now use the residue +2,
including the case d = 1. The BV theorem, normalization and prefix
estimates are those of Strip.SurvivorAP. -/
namespace GapTwo.Left
open Strip Strip.Survivor Finset Real Filter Classical
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section


variable {X d : ℕ} {θ : ℝ}




end
end GapTwo.Left
