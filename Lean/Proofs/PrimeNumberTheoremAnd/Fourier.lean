module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import PrimeNumberTheoremAnd.Sobolev

@[expose] public section

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas











end lemmas


@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv





