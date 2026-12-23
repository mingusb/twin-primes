module
public import MathlibNt.SieveTheory.LiLiuPrereqWFGeometry

@[expose] public section


/-!
# The actual geometric prime boxes

The lower grid is `D^(ε²(1+θ)^j)` and each box is the half-open interval
from one grid point to the next, intersected with a fixed finite sieve
prime set. Thus distinct labels give disjoint prime ranges, while repeated
labels retain all their divided-power multiplicity.

The final theorem specializes to Iwaniec's `θ = ε⁹` and source numerical
admissibility. It includes a fixed supplied small-prime weight. The subsequent
`LiLiuPrereqWFSmallRosser` supplies concrete upper/lower weights and their
finite sieve inequalities; their density remains a separate obligation.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility














end MathlibNt.SieveTheory.LiLiuPrereqWF
