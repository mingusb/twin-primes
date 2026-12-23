module
public import Submission.BombieriVinogradov.Assembly.PrimeCountingConversion.Main
public import Submission.BombieriVinogradov.Definitions.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section


set_option autoImplicit false

/-!
# Bombieri--Vinogradov solution boundary

The theorem type is the exact consumer-facing proposition. Its proof is
supplied by the checked prime-counting assembly.
-/

namespace BombieriVinogradov

theorem bombieriVinogradov : _root_.BombieriVinogradov := by
  exact PrimeCountingConversion.weighted_to_prime_counting

end BombieriVinogradov
