module
public import DriftError

@[expose] public section


namespace GapTwo.Drift
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real Classical Tail
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def scale (X : ℕ) := log (log X)

theorem scale_limit : Tendsto scale atTop atTop := Real.tendsto_log_atTop.comp logX




end
end GapTwo.Drift
