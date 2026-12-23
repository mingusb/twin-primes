module
public import ConductorSeries

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical
def scalar (b : ℝ) (p : ℕ) : ℝ :=
  if V ≤ log p then
    paidAt p * scale b (log p - V) * (vonMangoldt p/log p)
  else 0

theorem scalar_nonneg (b : ℝ) (p : ℕ) : 0 ≤ scalar b p := by
  unfold scalar
  split
  · rename_i hp
    have hk : 0 ≤ log p - V := sub_nonneg.mpr hp
    have hv : 0 < log p := lt_of_lt_of_le (by norm_num [V]) hp
    have ht := paid_nonneg p
    have hj : 0 ≤ vonMangoldt p := vonMangoldt_nonneg
    have he : 0 < eps := by norm_num [eps]
    have hu := U0
    have hy : 0 < V := by norm_num [V]
    unfold scale
    positivity
  · exact le_rfl

def sqr (b : ℝ) (p q N : ℕ) :=
  scalar b p * (wheel p q *
    column (blocks N) (range N) (base (log p)) (mainEntry p q)^2)

def full (b : ℝ) (p q N : ℕ) :=
  scalar b p * (wheel p q *
    form (blocks N) (range N) (base (log p)) (mainEntry p q) extraEntry (diag p))

theorem nonneg (b : ℝ) (p q N : ℕ) : 0 ≤ sqr b p q N :=
  mul_nonneg (scalar_nonneg _ _) (mul_nonneg (wheel_nonneg ..) (sq_nonneg _))

theorem compare (b : ℝ) (p q N : ℕ) : sqr b p q N ≤ full b p q N := by
  apply mul_le_mul_of_nonneg_left _ (scalar_nonneg ..)
  apply mul_le_mul_of_nonneg_left _ (wheel_nonneg ..)
  apply tensor
  intro i hi
  have a := (unit (mem_filter.mp hi).2.2).1
  unfold diag
  split <;> first | exact a | exact le_rfl

theorem col (p q N : ℕ) :
    column (blocks N) (range N) (base (log p)) (mainEntry p q) =
    ∑ d ∈ range N, term (log p) (ratio p q) d := by
  refine sum_congr rfl fun d h => ?_
  by_cases r : factorsOf d
  · rw [term,expand p q (dpos r) (mem_range.mp h)]
  · simp [base,term,r]

theorem square_limit (p q : ℕ) :
    Tendsto (fun N => column (blocks N) (range N) (base (log p)) (mainEntry p q) ^ 2)
      atTop (𝓝 (G (log p) (ratio p q) ^ 2)) := by
  simp only [col]
  exact (converges (log p) (ratio p q) (fun _ => ratio_abs p q)).hasSum.tendsto_sum_nat.pow 2

#print axioms compare
#print axioms square_limit
end
end PrimeWindows.Brun.Pole.Gu
