module
public import PairReceipt

@[expose] public section


/-! Prices can be traded between the first eight terms and the
switched products. The pair count is absent from the pooled input.
All estimates here use the same family of primes at every cutoff. -/
namespace Calculator.TwinCharge
open Filter Finset Real PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.SieveDigits PrimeWindows.Benchmark.Overlap
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
attribute [local irreducible] trial area PairBand.saving normal
  Alternative.opening Alternative.extension DoubleSieve.credit

def li : ℝ := 5.81637*exp (-eulerMascheroniConstant)
def outside (x : ℕ) := signed (trial x).orig x - (trial x).singles x + payment (trial x).next x
def budget (d : ℝ) := up outside (base-2*(normal+d)+li*mass)

/-- The component estimates suffice. The two directions of the
inequality are allowed to compensate at each x. -/
theorem assemble (b : Alternative.first) (s : Alternative.extra)
    (w : switchedPrice li) : budget DoubleSieve.credit := by
  intro ε p
  have e : 0 < ε/3 := by positivity
  filter_upwards [b _ e,s _ e,w _ e] with x r t m
  unfold outside
  rw [← Alternative.split]
  linarith only [r,t,m]

theorem pool {d : ℝ} (h : budget d) (p : PairBand.PairSieve) :
    CountLimit (Overlap.cap li (PairBand.saving+d)) := by
  intro ε u
  have a := initial_cost (d:=0.725) (show 0 < ε/2 by positivity) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.725 = 0.275 by norm_num] at a
  filter_upwards [a,h ε u,pair_iff.mpr p ε u,eventually_ge_atTop 1] with x m t v g
  have c := cover (trial x).next x
  rw [last x g,Change.separate] at c
  unfold outside base mass at t
  unfold Overlap.cap
  linarith only [c,m,t,v,mul_nonneg u.le (forecast_ge x)]

theorem price_line (d : ℝ) :
    Overlap.cap li (PairBand.saving+d) < 3.186386651492895-2*d/5 := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg,one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  unfold Overlap.cap li
  linarith only [l,area_floor,PairPrice.integral]

theorem ceiling {d goal : ℝ} (h : budget d) (p : PairBand.PairSieve)
    (lim : 3.186386651492895-2*d/5 ≤ goal) : CountLimit goal := by
  intro ε e
  filter_upwards [pool h p ε e] with x v
  exact v.trans (mul_le_mul_of_nonneg_right
    (add_le_add (le_trans (price_line d).le lim) le_rfl) (forecast_ge x))

theorem original_goal (h : budget 0.001329797732238) (p : PairBand.PairSieve) :
    CountLimit 3.1858547324 := ceiling h p (by norm_num)

theorem revised_goal (b : Alternative.first) (s : Alternative.extra)
    (w : switchedPrice li) (p : PairBand.PairSieve) : CountLimit 3.185798639492895 :=
  ceiling (assemble b s w) p (by linarith only [DoubleSieve.profit])

#print axioms pool
#print axioms original_goal
#print axioms revised_goal

end
end Calculator.TwinCharge
