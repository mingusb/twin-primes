module
public import OrderComparison

@[expose] public section


/-! Uniformity for the base and the real cutoff. Our handling
of the gcd in FactorOverlap replaces the appeal to Wigert's theorem
in the published proof, §3. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open Filter

/-- The definition P_a(x) used by Li and Pomerance includes even
composites and also includes noncoprime bases. -/
def count (A : ℕ) (x : ℝ) := (rejects A ⌊x⌋₊).card







end
end SingleBase.Pom
