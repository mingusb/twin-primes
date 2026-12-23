module
public import ProductGrowth

@[expose] public section


/-! Integer parameter selection. Put l = floor(log₂ X), m = floor(log₂ l).
No numerical evaluation of the double exponential threshold is needed. -/
namespace ShiftTest.Facts.Products
noncomputable section

def degree (s : ℕ) := 4*s+4
def depth (s : ℕ) := 2*s+1


structure Scale (s X : ℕ) where
  m : ℕ
  t : ℕ
  K : ℕ
  mlo : 16 ≤ m
  tlo : depth s + degree s*s ≤ t
  thi : t ≤ 2^m
  bases : 2^m ≤ Nat.log 2 X
  supply : 4*(degree s*m) ≤ 2^m
  lo : 2^(2*degree s*m*t) ≤ X
  hi : X < 2^(2*degree s*m*(t+1))
  cover : X < 2^K
  overhead : 4*K ≤ 2^(2*m)


variable {s X : ℕ}



end
end ShiftTest.Facts.Products
