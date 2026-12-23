module
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Generic Selberg main-term identities

Identities for the Selberg terms of an arbitrary `BoundingSieve`: the prime
value of `g`, and the closed factorization of the divisor sum
`Σ_{d | P} g(d) = ∏_{p | P} (1 - ν(p))⁻¹` over the squarefree sifting
product.  These are the finite algebraic core of the Selberg main term,
shared by every Goldbach-type sieve problem.
-/

namespace AnalyticNumberTheory.Sieve

open Finset Real



end AnalyticNumberTheory.Sieve
