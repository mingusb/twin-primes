module
public import GapPartition

@[expose] public section


/-! Exact comparisons of the two profiles in SY Table A.6. Each
row contains an extra point at the right-hand limit of the last
inner knot. All knot data are in units of 10^(-15). -/
namespace PrimeWindows.Gap.Knots
open Finset Classical
noncomputable section


structure Line where
  v : ℕ
  u : ℕ
  d : ℕ
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  knots : List (ℤ × ℤ)

def start (a : Line) : ℕ :=
  23680632001327476*(a.c0-a.c1+a.c2-a.c3).natAbs










end
end PrimeWindows.Gap.Knots
