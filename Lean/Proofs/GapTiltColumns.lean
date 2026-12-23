module
public import GapOutward

@[expose] public section


/-! The omitted projection coordinate can be different from the
failing deletion. Use the short tilted mass bound on it, and only
32 powers on the remaining coordinates. All comparisons are integral. -/
namespace PrimeWindows.Gap.Renewal.Omitted
open Knots
set_option maxRecDepth 15000
set_option maxHeartbeats 14000000

-- The two maxima have a common denominator of 10^50.
def outer (a : Line) := max (55*a.u*10^33) (6102*start a*a.v)
def inner (a : Line) := 55*a.d*10^33 + 2850*start a*a.u

def sixteen (f : Line → ℕ) (i : ℕ) :=
  (lines.zipWith (fun a row => f a * (row[i]?.getD 0)^16) steps).sum

-- The squared columns have denominators 10^148 and 10^484.
-- The weights 0.2866 and 33 * 1.04 * 0.121 are in units of 10^(-5).
def part (f : Line → ℕ) (i : ℕ) :=
  (if i = 15 then 92 else 1) *
    (28660 * column f i ^ 2 * 10^336 + 415272 * sixteen f i ^ 2)

def fee (f : Line → ℕ) :=
  ((List.range 16).map (part f)).sum * 65360000000 * 10^19

theorem outer_cap : fee outer ≤ 6770427053 * 104 * 10^489 := by decide +kernel
theorem inner_cap : fee inner ≤ 4002914143 * 104 * 10^489 := by decide +kernel

#print axioms outer_cap
#print axioms inner_cap
end PrimeWindows.Gap.Renewal.Omitted
