module
public import BrunPadCost
public import BrunWidths

@[expose] public section


namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem payment_step {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    (⟨a,b,n⟩ : Row).moment + bothPrimes a = bothPrimes b := by
  rw [add_comm,bothPrimes,bothPrimes,Row.moment,centers,sum_filter,←mul_add]
  exact congrArg (2 * ·) (sum_range_add_sum_Ico (fun x => if TwinsAt x then x else 0) h)



end
end PrimeWindows.Brun.Repair
