module
public import ShiftRough
public import Mathlib.Data.Nat.Cast.Order.Field

@[expose] public section


/-! Exact cost of cutting off inclusion-exclusion, before any asymptotics.
A long discarded divisor is charged once per multiple in [1,x]. The
square-moment step allows weights even when they correlate with errors. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section

def hit (x : ℕ) (U : Finset ℕ) :=
  U.biUnion fun d => (Ioc 0 x).filter fun n => d ∣ n

open Classical in
def tail (P : ℕ → Prop) (x h : ℕ) :=
  (Ioc h x).filter fun d => onlyPrimes P d



open Classical in
theorem truncated {P : ℕ → Prop} {x n h : ℕ} (a : n ∈ Ioc 0 x)
    (b : n ∉ hit x (tail P x h)) :
    (if onlyPrimes (fun i => ¬P i) n then (1:ℝ) else 0) =
    ∑ d ∈ n.divisors, if onlyPrimes P d ∧ d ≤ h then
      (ArithmeticFunction.moebius : AF) d else 0 := by
  obtain ⟨p,t⟩ := mem_Ioc.mp a
  refine (rough_sum P p.ne').trans (sum_congr rfl ?_)
  intro d hd
  by_cases e : onlyPrimes P d
  · have f := Nat.dvd_of_mem_divisors hd
    have z : d ≤ h := by
      by_contra! l
      exact b (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨l,(Nat.le_of_dvd p f).trans t⟩,e⟩,mem_filter.mpr ⟨a,f⟩⟩)
    simp [e,z]
  · simp [e]




#print axioms truncated


end
end PrimeWindows.FixedShift
