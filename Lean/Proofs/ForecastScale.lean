module
public import PopulationExchange
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section


/-! An elementary lower bound for the normalization. We compare with
the telescoping product over all integers, including composites. -/
namespace PrimeWindows.Benchmark
open Finset Real Filter
noncomputable section

def kernel (p : ℕ) := if 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else (1:ℝ)

def localFactor (p : ℕ) :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else (1:ℝ)

theorem kernel_ok (p : ℕ) :
    0 ≤ kernel p ∧ kernel p ≤ localFactor p ∧ kernel p ≤ 1 := by
  have top : 1 - 1 / ((p:ℝ)-1)^2 ≤ 1 := sub_le_self _ (by positivity)
  unfold kernel localFactor
  by_cases h : 2 < p
  · have h' : 2 < (p:ℝ) := by exact_mod_cast h
    have hi : 1 ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith : 1 ≤ (p:ℝ)-1)
    have pos : 0 < ((p:ℝ)-1)^2 := by linarith
    rw [ite_eq_left h]
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa using hi)),by split <;> first | exact top | exact le_rfl,top⟩
  simp [h]

theorem telescopes (n : ℕ) :
    (∏ p ∈ range (n+3), kernel p) = ((n:ℝ)+2) / (2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num [prod_range_succ,kernel]
  | succ n ih =>
    rw [show n.succ+3 = (n+3)+1 by omega,prod_range_succ,ih,kernel,ite_eq_left (by omega)]
    push_cast
    have d : 0 < (n:ℝ)+3-1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    field_simp
    ring

theorem product_floor (s : Finset ℕ) : (1:ℝ)/2 ≤ ∏ p ∈ s, localFactor p := by
  let n := s.sup id
  have sub : s ⊆ range (n+3) := by
    intro p hp
    have bound : p ≤ n := le_sup (f:=id) hp
    exact mem_range.mpr (by omega)
  have low : (1:ℝ)/2 ≤ ∏ p ∈ range (n+3), kernel p := by
    rw [telescopes,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact low.trans ((prod_le_prod_of_subset_of_le_one₀ sub
    (fun p _ => (kernel_ok p).1) (fun p _ _ => (kernel_ok p).2.2)).trans
    (Finset.prod_le_prod₀ (fun p _ => (kernel_ok p).1) (fun p _ => (kernel_ok p).2.1)))

theorem normalization : (1:ℝ) ≤ 2 * ∏' p, localFactor p := by
  by_cases h : Multipliable localFactor
  · have g : (1:ℝ)/2 ≤ ∏' p, localFactor p := ge_of_tendsto' h.hasProd product_floor
    linarith
  rw [tprod_eq_one_of_not_multipliable h]
  norm_num

theorem scale (x : ℕ) : (x:ℝ)/(log x)^2 ≤ forecast x :=
  div_le_div_of_nonneg_right
    (by simpa only [one_mul,localFactor] using mul_le_mul_of_nonneg_right normalization (Nat.cast_nonneg (α:=ℝ) x))
    (sq_nonneg _)

theorem forecast_ge (x : ℕ) : 0 ≤ forecast x := (by positivity : 0 ≤ (x:ℝ)/(log x)^2).trans (scale x)

theorem forecast_gt {x : ℕ} (h : 1 < x) : 0 < forecast x := by
  have t : (1:ℝ) < x := by exact_mod_cast h
  have hx : 0 < log (x:ℝ) := log_pos t
  exact lt_of_lt_of_le (by positivity) (scale x)

#print axioms normalization
#print axioms forecast_gt
end
end PrimeWindows.Benchmark
