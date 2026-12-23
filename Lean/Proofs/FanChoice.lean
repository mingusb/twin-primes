module
public import SieveGamma
public import FanDensity
public import FanLevel

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


open PrimeWindows.Gap.Renewal PrimeWindows.Benchmark.SieveDigits Set Real

def aperture (δ : ℝ) (x : V 5) := level δ (x 3) (x 2) (x 1) - part x
def well (δ : ℝ) (x : V 5) :=
  let D := level δ (x 3) (x 2) (x 1)
  2*x 3 < D ∧ x 3+2*x 2 < D ∧ x 3+x 2+2*x 1 < D ∧
    x 3+x 2+x 1+2*x 0 < D
open scoped Classical in
def best (δ : ℝ) (x : V 5) (F : ℝ → ℝ) (w : ℝ) :=
  if well δ x then min (F (aperture δ x/x 0)/x 0) w else w

def rough (x : V 5) := Buchstab.density ((1-part x)/x 1)
def switch (g : ℝ) (x : V 5) := g * rough x / x 1




