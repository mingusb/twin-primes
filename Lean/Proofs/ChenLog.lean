module
public import ChenMedium
public import ChenOuterCertificate

@[expose] public section


namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

theorem log_curve {t : ℝ} (h : t ∈ Set.Icc 0.1 H) :
    log (2-3*t) < Poly.P (1-3*t) := by
  obtain ⟨a,b⟩ := h
  unfold H at b
  rw [show 2-3*t = 1+(1-3*t) by ring]
  exact Poly.log_majorant (by linarith) (by linarith)


end
end GapTwo.Chen
