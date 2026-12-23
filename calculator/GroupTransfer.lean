import GroupDensity

namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.Overlap PrimeWindows.Benchmark.SieveDigits
open Calculator.TwinCharge Calculator.Switching Filter Real
attribute [local irreducible] trial SieveDigits.area TwinCharge.normal PairBand.saving DoubleSieve.credit total

/-- A price per unit mass can be paid by trying the four short factors
separately. The complement retains the old coefficient. -/
def purchased (f : V 3 → ℝ) (m : ℝ) :=
  charges f ∧ m + cumulative (fun _ => 1) tags ≤ TwinCharge.mass ∧
  TwinCharge.up (fun x => payment (trial x).next x) (li*m + cumulative f tags)

theorem expense {f : V 3 → ℝ} {m : ℝ} (h : purchased f m) :
    li*m + cumulative f tags ≤ li*TwinCharge.mass-total := by
  have a : 0 < li := by linarith only [Ceiling.price.1]
  have b := sum_prices h.1 tags
  rw [← total] at b
  linarith only [b,mul_le_mul_of_nonneg_left h.2.1 a.le]

theorem paid {f : V 3 → ℝ} {m : ℝ} (h : purchased f m) : repairBill := by
  intro e a
  filter_upwards [h.2.2 e a] with x v
  exact v.trans (mul_le_mul_of_nonneg_right (add_le_add (expense h) le_rfl) (forecast_ge x))

theorem both_rates {f : V 3 → ℝ} {m : ℝ}
    (h : purchased f m) (q : PairBand.PairSieve) :
    (prior → removed → CountLimit 3.185724292952299) ∧
    (Alternative.first → Alternative.extra → CountLimit 3.185136280952299) :=
  ⟨fun a b => simple a b (items q (paid h)),fun a b => upper a b (items q (paid h))⟩

#print axioms paid
#print axioms both_rates
end
end Calculator.GroupPrice
