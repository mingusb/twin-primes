module
public import Submission.BombieriVinogradov.Helpers.RealAnalysis.LogarithmicEulerDecay
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions
public import Submission.BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Imprimitive.ChebyshevCorrection
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public section


/-!
# Exponential decay of the finite Euler correction

The uniform logarithmic Euler mass estimate bounds the difference between
the ambient and primitive character Chebyshev sums at the selected scale.
-/
set_option autoImplicit false

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_characterChebyshevSum_sub_primitive_le_exp
    {a : Real} (ha : a <= (1 / 2 : Real)) {N x : Nat} [NeZero N]
    (hN : 3 <= N) (chi : _root_.DirichletCharacter Complex N)
    (hx : 3 <= x)
    (hMod : (N : Real) <= Real.exp (Real.sqrt (Real.log x))) :
    norm (characterChebyshevSum x chi -
      characterChebyshevSum x chi.primitiveCharacter) <=
        (48 / Real.log (2 : Real)) *
          ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hxPos : 0 < x := Nat.lt_of_lt_of_le (by decide : 0 < 3) hx
  exact (norm_characterChebyshevSum_sub_primitive_le (NeZero.ne N) chi hxPos).trans
    (BombieriVinogradov.RealAnalysis.logarithmicEulerMass_le_exp ha hN hx hMod)

end BombieriVinogradov.SiegelWalfisz
