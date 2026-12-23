module
public import UnionPrice

@[expose] public section


/-! Lower rounding of the direct deduction alone, without any
estimate for products with a composite neighbour. -/
namespace PrimeWindows.Regions.SinglePrice
open PrimeWindows.Regions.UnionPrice

def point (i j : ℕ) := directCost (D i j)
def paid (i j : ℕ) := 10^4*N*point i j/((i+1)*(j+1)*(N-i-j))
def row (q i : ℕ) := ((cols q i).map (paid i)).sum
def total (a stop q : ℕ) := ((List.range' a (stop-a)).map (row q)).sum
end PrimeWindows.Regions.SinglePrice
