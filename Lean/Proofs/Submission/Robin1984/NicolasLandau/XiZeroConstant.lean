module
public import Submission.Robin1984.NicolasLandau.XiDivisorCriticalLine

@[expose] public section


/-!
## Provenance

- Classification: **Direct source formalization**.
- Mathematical source: Guy Robin (1984), especially the weighted explicit formula and Lemmas 1 and 2.
- Formalization note: The mathematical identity or bound is source-based; the multiplicity-aware indexing, interchange proofs, and Lean decomposition are formalization work.
- PROVENANCE-END
-/

/-!
# Robin's multiplicity-counted xi zero constant

This module evaluates the complete xi divisor sum under RH.  Its index is the
analytic divisor index, so every zero occurs with its proved multiplicity.
-/

namespace Robin1984

noncomputable section

open Complex
open scoped BigOperators
open scoped ComplexConjugate





/-- The derivative of any degree-one xi Hadamard polynomial is the
logarithmic derivative of xi at zero. -/
theorem riemannXi_hadamardPolynomialDerivative_eval_eq_logDeriv_zero
    {P : Polynomial Complex} (hDegree : P.degree <= 1)
    (hFactorization : forall z : Complex,
      riemannXi z =
        Complex.exp (Polynomial.eval z P) *
          Complex.Hadamard.divisorCanonicalProduct 1 riemannXi Set.univ z)
    (z : Complex) :
    Polynomial.eval z P.derivative = logDeriv riemannXi 0 := by
  have hZeroAway :
      forall p : RiemannXiDivisorZeroIndex,
        Not ((0 : Complex) = riemannXiDivisorZeroValue p) := by
    intro p
    exact (riemannXiDivisorZeroValue_ne_zero p).symm
  have hAtZero :=
    logDeriv_riemannXi_eq_polynomial_derivative_add_tsum
      (P := P) (z := (0 : Complex)) hFactorization hZeroAway
  have hZeroFunction :
      (fun p : RiemannXiDivisorZeroIndex =>
        (1 / ((0 : Complex) - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) =
        (fun _p : RiemannXiDivisorZeroIndex => (0 : Complex)) := by
    funext p
    have hpZero : Not (riemannXiDivisorZeroValue p = 0) :=
      riemannXiDivisorZeroValue_ne_zero p
    field_simp [hpZero]
    ring
  have hAtZeroExact :
      logDeriv riemannXi 0 = Polynomial.eval 0 P.derivative := by
    rw [hZeroFunction] at hAtZero
    simpa using hAtZero
  calc
    Polynomial.eval z P.derivative =
        Polynomial.eval 0 P.derivative :=
      Polynomial.eval_derivative_eq_eval_derivative_zero_of_degree_le_one
        hDegree z
    _ = logDeriv riemannXi 0 := hAtZeroExact.symm


end

end Robin1984
