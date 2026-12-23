module


public import PrimeNumberTheoremAnd.Fourier
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open ArithmeticFunction hiding log
open Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev







open Classical in






noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊






































