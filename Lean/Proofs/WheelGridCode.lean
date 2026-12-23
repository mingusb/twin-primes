module
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu.Wheel.Grid

/-- Integer interval arithmetic. All divisions round towards zero. -/
def B : ℕ := 10^24
def unit : ℕ := 4*10^21
def S : ℕ := 35*10^10*250
def down (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => let z := down a n; z*z/B

def up (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => let z := up a n; z*z/B + 1

def loExp (j : ℕ) := down (B - (j/2^28 + 1)) 28
def hiExp (j : ℕ) := up (B*B/(B + j/2^28) + 1) 28

def left (i : ℕ) := B*loExp ((i+1)*unit)/hiExp (4*B)
def right (i : ℕ) := B*hiExp (i*unit)/loExp (4*B)+1
def steps (i : ℕ) := 22*B/left i + 1

def tile (i : ℕ) := if i.gcd 210 = 1 then B/i else 0

def below (q : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | i,n+1 => tile i + q*below q (i+1) n/B

def above (q : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 100*B
  | i,n+1 => tile i + q*above q (i+1) n/B + 2

def lhs (i : ℕ) := below (loExp (right i)) 0 (steps i)
def rhs (i : ℕ) := above (hiExp (left i)) 0 (steps i)

def width (i : ℕ) := max
  (4500871226*35*250*B + 8*10^10*(i+1)*B - (lhs i*S + 32*10^10*250*B))
  (rhs i*S + 32*10^10*250*B - (4500871225*35*250*B + 8*10^10*i*B))

def test (i : ℕ) : Bool :=
  let w := width i
  let L := left i
  let R := right i
  decide (1000*w ≤ 145*L*S ∧
    (1000*w)^2 ≤ (116*S)^2*L*B ∧
    (4*B ≤ R → 1000*w ≤ 31*L*S) ∧
    (L ≤ B → (1000*w)^2 ≤ (100*S)^2*L*B))

def pass (i : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => pass i j && test (i+j)

end PrimeWindows.Brun.Pole.Gu.Wheel.Grid
