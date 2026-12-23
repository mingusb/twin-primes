module
public import StepLog

@[expose] public section


namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


def U : ℕ → ℚ → ℚ → ℚ
  | 0, a, b => let m := (a+b)/2; (b-a)*(u (m-1)/m)
  | n+1, a, b => let m := (a+b)/2; U n a m + U n m b
def L (r : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, a, b => let m := (a+b)/2; (b-a)*((l (r*a-1)+l (r*b-1))/2/(m*(1-m)))
  | n+1, a, b => let m := (a+b)/2; L r n a m + L r n m b
def step (n : ℕ) (s r : ℚ) := -U n 2 (r-1) + L r n (1-1/s) (1-1/r)/2 -
    (654/1400)*((r+s)*u (r/s)-2*(r-s))
