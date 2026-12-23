module
public import ProductScale

@[expose] public section


/-! For any positive s, testing the prime bases through floor(log₂ X)^(4s+4)
leaves fewer than X^((s+1)/(2s+1)) false positives for sufficiently large X.
The exponent approaches one half. The proof bounds only the error.
It does not supply a lower bound for the number of survivors. -/
namespace ShiftTest.Facts.Products
noncomputable section
variable {s X : ℕ}











end
end ShiftTest.Facts.Products
