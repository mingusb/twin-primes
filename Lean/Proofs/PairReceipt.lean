module
public import PairCancellation

@[expose] public section

/-! Match the sum in (10.1), not just its main term. This equivalence
needs no asymptotic sieve theorem. -/
namespace Calculator.TwinCharge
open Real Filter MeasureTheory PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.SieveDigits
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

theorem trial_ok {x : ℕ} (h : 1 ≤ x) : PairBand.original x (trial x).next := by
  have g : (1:ℝ) ≤ x := by exact_mod_cast h
  simp only [PairBand.original,trial,max_eq_right g,and_self]

theorem same_pairs {x : ℕ} (h : 1 ≤ x) {r : Cuts} (e : PairBand.original x r) :
    (trial x).pairs x = PairBand.pairs r x := by
  have g : (1:ℝ) ≤ x := by exact_mod_cast h
  unfold Change.pairs PairBand.pairs
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [delta,trial,max_eq_right g,e.1,e.2.1,e.2.2.2.1]
  split <;> simp

attribute [local irreducible] trial PairBand.saving PairBand.price normal area

theorem pair_iff : restored PairBand.saving ↔ PairBand.PairSieve := by
  constructor
  · intro q _ η u
    filter_upwards [q η u,eventually_ge_atTop 1] with x a hx r e
    rw [← same_pairs hx e,cancellation]
    exact a
  · intro q η u
    filter_upwards [q PairBand.valid η u,eventually_ge_atTop 1] with x a hx
    rw [same_pairs hx (trial_ok hx),← cancellation]
    exact a _ (trial_ok hx)

theorem paired (q : PairBand.Twofold) : restored PairBand.saving :=
  pair_iff.mpr (PairBand.apply_sieve q)

#print axioms pair_iff
#print axioms paired
end
end Calculator.TwinCharge
