module
public import MathlibNt.SieveTheory.Switching.SourceSieve
public import MathlibNt.SieveTheory.Selberg.SelbergUpperBound

@[expose] public section


/-!
# Varying-prime sieves and cutoff corrections

Upper Rosser certificates and weighted Bombieri--Vinogradov remainders control
the medium-prime aggregate. Nonreduced residues and cutoff fibers are bounded
explicitly before comparison with the corrected weighted count.

All declarations retain the `MathlibNt.SieveTheory.SwitchingPrinciple` namespace.
-/

open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

set_option maxHeartbeats 6000000

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset
open MeasureTheory intervalIntegral

open scoped Classical
open scoped Asymptotics

namespace Internal
end Internal

open Internal















































end MathlibNt.SieveTheory.SwitchingPrinciple
