module
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedHadamardConstant
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.CompletedLogDerivativeZeroSum
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section


/-!
# Constant form of the completed-function logarithmic derivative

This module uses the derivative constancy of a degree-one polynomial to replace
the evaluation-dependent polynomial term by the canonical Hadamard constant.
-/

set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem logDeriv_symmetricCompletedLFunction_eq_hadamardConstant_add_tsum
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {B : Complex}
    (hB : IsCompletedLFunctionHadamardConstant chi B)
    {z : Complex}
    (hz : forall p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      z ≠ Complex.Hadamard.divisorZeroIndex₀_val p) :
    logDeriv (symmetricCompletedLFunction chi) z =
      B +
        ∑' p : Complex.Hadamard.divisorZeroIndex₀
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
          (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
  choose P hDegree hFactorization hBEq using hB
  calc
    logDeriv (symmetricCompletedLFunction chi) z =
        Polynomial.eval z P.derivative +
          ∑' p : Complex.Hadamard.divisorZeroIndex₀
              (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
            (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
              1 / Complex.Hadamard.divisorZeroIndex₀_val p) :=
      logDeriv_symmetricCompletedLFunction_eq_polynomial_derivative_add_tsum
        hchi hPrimitive hFactorization hz
    _ = B +
        ∑' p : Complex.Hadamard.divisorZeroIndex₀
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
          (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
      rw [Polynomial.eval_derivative_eq_eval_derivative_zero_of_degree_le_one
        hDegree z, ← hBEq]


end BombieriVinogradov.SiegelWalfisz
