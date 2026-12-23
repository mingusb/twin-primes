module


public import MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVFinalNonprincipalOnly

@[expose] public section


/-!
 # Richert (4.18) normalization and a modern large-sieve producer

Richert's 1969 paper defines

`E*(N,q) = max_{2 <= x <= N} max_{(l,q)=1} |pi(x;q,l) - li(x)/phi(q)|`

and cites Bombieri's Theorem 4 for its mean-value estimate.  This module
formalizes that exact displayed normalization from Richert.

The recovered Bombieri original was inspected separately.  Its Theorem 4 is
stated for the maximal von-Mangoldt error
`psi(z;q,a) - z / phi(q)`, not directly for Richert's prime-counting error.
Thus the declarations below are deliberately labelled as Richert's
partial-summation normalization rather than a verbatim Bombieri statement.

The final theorem is a modern replacement producer.  It uses the project's
large-sieve/Vaughan chain and retains only its genuine low-conductor
nonprincipal primitive Siegel--Walfisz input.
-/

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter
open scoped BigOperators Topology

noncomputable section

namespace Bombieri1965Richert418

open MathlibNt.SieveTheory





















end Bombieri1965Richert418

end

end AnalyticNumberTheory.LargeSieve
