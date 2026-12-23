module
public import TableInputs
public import FiveCredit

@[expose] public section


/-! Conditional transfer from the priced sieve components to the three
counting benchmarks. No analytic estimate is introduced as an axiom.
The signed and nonnegative parts use exactly the same five cuts. -/
namespace PrimeWindows.Reprice
open PrimeWindows.Benchmark PrimeWindows.TwinBins Filter
noncomputable section

def cuts (x : ℕ) (h : 1 < x) : Cuts :=
  let H : 1 ≤ (x:ℝ) := by exact_mod_cast h.le
  ⟨(x:ℝ)^(0.12313:ℝ),(x:ℝ)^(0.163:ℝ),(x:ℝ)^(0.210:ℝ),
   (x:ℝ)^(0.26231:ℝ),(x:ℝ)^(0.27420:ℝ),
   Real.rpow_le_rpow_of_exponent_le H (by norm_num),
   Real.rpow_le_rpow_of_exponent_le H (by norm_num),
   Real.rpow_le_rpow_of_exponent_le H (by norm_num),
   Real.rpow_le_rpow_of_exponent_le H (by norm_num)⟩

def signedCap : ℝ := 15.430528360332 + 0.003450184851 + 5/10^10 -
  2*(0.032613540979+0.011307568449+0.031272407291+0.009975512705)

def costCap : ℝ := 3.237328*0.192421369233 - 0.002161393113


def SignedEstimate : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ h : 1 < x,
    signed (cuts x h) x ≤ (signedCap+η)*forecast x

def RepairEstimate : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ h : 1 < x,
    payment (cuts x h) x ≤ (costCap+η)*forecast x


structure ThreePrices : Prop where
  p12 : Triple.Price Triple.r12 3.246034 0.010015434209
  p13 : Triple.Price Triple.r13 3.246034 0.008658387887
  p14 : Triple.Price Triple.r14 3.246034 0.000780114490




structure Inputs : Prop where
  signed : SignedEstimate
  payment : RepairEstimate
  base : Triple.ChenInput
  sizes : Triple.MassInput
  prices : ThreePrices
  exclusion : StripPrice 3 4 3.246034




end
end PrimeWindows.Reprice
