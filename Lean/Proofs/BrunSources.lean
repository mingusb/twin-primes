module
public import BrunConnect

@[expose] public section


/-! Inputs split into three measurements. The centre convention counts a shared prime twice, once for each pair to which it belongs. -/
namespace PrimeWindows.Brun
open Finset

open checks

/-- The sum of both primes in every pair with centre below n. -/
def bothPrimes (n : ℕ) := 2 * ∑ x ∈ range n, if TwinsAt x then x else 0


theorem add_mass {a b : ℕ} {qs : List Row} (h : Covers a b qs) :
    bothPrimes a + moment qs = bothPrimes b := by
  induction qs generalizing a with
  | nil => simp [bothPrimes,moment,show a = b from h]
  | cons q qs ih =>
    obtain ⟨eq,acc,tail⟩ := (show q.start = a ∧ Accurate q ∧ Covers q.stop b qs from h)
    subst a
    have step : bothPrimes q.start + q.moment = bothPrimes q.stop := by
      rw [bothPrimes,bothPrimes,Row.moment,centers,sum_filter,←mul_add]
      exact congrArg (2 * ·) (sum_range_add_sum_Ico (fun x => if TwinsAt x then x else 0) acc.2.1)
    rw [←ih tail,moment,List.map_cons,List.sum_cons,←add_assoc,step]
    rfl


def FirstVerified (xs : Book) : Prop :=
  Checked first.u first.v xs (10^17) (10^18) first.lowCharge first.highCharge

def SecondVerified (ys : Book) : Prop :=
  Checked second.u second.v ys (10^18) (10^19) second.lowCharge second.highCharge



end PrimeWindows.Brun
