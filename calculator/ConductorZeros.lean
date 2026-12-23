import ConductorHalf

namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

/-- Only finite energy estimates are needed for the entries
from the explicit formula. The cancellation of weights is local. -/
def SquareSums (e : ℕ → Entry) :=
  ∀ n : ℕ, (∑ i ∈ range n, (e i).left) ≤ capA ∧
    (∑ i ∈ range n, (e i).right) ≤ capB

theorem left_sum {e : ℕ → Entry} (s : SquareSums e) :
    Summable (fun i => (e i).left) :=
  summable_of_sum_range_le (fun i => (e i).lp) (fun i => (s i).1)
theorem right_sum {e : ℕ → Entry} (s : SquareSums e) :
    Summable (fun i => (e i).right) :=
  summable_of_sum_range_le (fun i => (e i).rp) (fun i => (s i).2)
theorem complex_sum {e : ℕ → Entry} (s : SquareSums e) :
    Summable (fun i => (e i).z) := by
  apply Summable.of_norm_bounded (((left_sum s).add (right_sum s)).div_const 2)
  intro i
  have h := sq_nonneg (√(e i).left - √(e i).right)
  rw [sub_sq,Real.sq_sqrt (e i).lp,Real.sq_sqrt (e i).rp] at h
  exact (e i).local_bound.trans (by linarith)

/-- The remaining explicit formula and the two energies, for the
particular weights defined here and a fixed indexing of the terms. -/
def Formula (b : ℝ) (e : ℕ → ℕ → Entry) :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, h ≤ L ∧
     (∑' p, sieve b N p) ≤ (∫ t in (0:ℝ)..L, polar b (gHalf N) t) +
       budget * ‖∑' i, (e N i).z‖ + ε

def explicit_inputs {b : ℝ} (hb : minB ≤ b) (g : Upper b)
    {e : ℕ → ℕ → Entry} (f : Formula b e) (s : ∀ N, SquareSums (e N)) :
    Transform b := by
  intro N
  refine {
    A := ∑' i, (e N i).left
    B := ∑' i, (e N i).right
    Z := ∑' i, (e N i).z
    G := gHalf N
    entries := e N
    first := (left_sum (s N)).hasSum
    second := (right_sum (s N)).hasSum
    sum := (complex_sum (s N)).hasSum
    boundA := (left_sum (s N)).tsum_le_of_sum_range_le (fun k => (s N k).1)
    boundB := (right_sum (s N)).tsum_le_of_sum_range_le (fun k => (s N k).2)
    half := half_bound hb g N
    formula := ?_ }
  intro j hj
  obtain ⟨l,d,r⟩ := f N j hj
  exact ⟨l,d,integ _ _ d,r⟩

open Running Endpoint Table19 PrimeWindows.checks
attribute [local irreducible] common brun partialSum
theorem explicit_price {b : ℝ} (hb : minB ≤ b) (lo : Lower b) (hi : Upper b)
    {e : ℕ → ℕ → Entry} (f : Formula b e) (s : ∀ N, SquareSums (e N))
    (p : Prefix17) (x : Census (PrimeWindows.Brun.expand dFull0))
    (y : Census (PrimeWindows.Brun.expand dFull1)) :
    brun < 2.07599611359636 ∧ (Positions → brun < 2.07599610901016) :=
  brun_price hb lo (explicit_inputs hb hi f s) p x y

#print axioms complex_sum
#print axioms explicit_inputs
#print axioms explicit_price
end
end PrimeWindows.Brun.Pole.Gu
