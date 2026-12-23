import RegionSupport

/-! One price per cell, optimized over the direct and the further
Buchstab options. All floors here are lower roundings. -/
namespace PrimeWindows.Regions.UnionPrice

def N : ℕ := 5040
def direct (l h : ℕ) := min (5*(N-h)) (2*N+3*l)
def shifted (l h : ℕ) := min (5*(N-h-1050)) (2*N+3*l+3024)
def directCost (a : ℕ) := (3250686800*a-10^10*N)/a
def price (h : ℕ) :=
  let u := h-3*N
  5*N*10^9*u*u/((3*N+u)*(2*N+u)*(N+u))

def D (i j : ℕ) :=
  let k := N-i-j
  max (direct i (i+1)) (max (direct j (j+1)) (direct (k-2) k))
def E (i j : ℕ) :=
  let k := N-i-j
  max (D i j) (max (shifted i (i+1)) (max (shifted j (j+1)) (shifted (k-2) k)))
def point (i j : ℕ) := max (directCost (D i j)) (price (E i j))
def paid (i j : ℕ) := 10^4*N*point i j/((i+1)*(j+1)*(N-i-j))

def cols (q i : ℕ) :=
  let u := max (i+1) q
  List.range' u ((N-i-3)/2+1-u)
def row (q i : ℕ) := ((cols q i).map (paid i)).sum
def total (a stop q : ℕ) := ((List.range' a (stop-a)).map (row q)).sum
def sum := total 420 1680 1680 + total 700 1440 1440 + 2*total 1440 1680 0

end PrimeWindows.Regions.UnionPrice
