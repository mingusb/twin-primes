module
public import SieveGamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-! A positive polynomial minorant of the logarithm and a
primitive evaluator for exact integration. -/
namespace PrimeWindows.Benchmark.SieveDigits
open Real MeasureTheory Set
noncomputable section

def odds (t : ℝ) := 2*(t+t^3/3+t^5/5+t^7/7)

def tail (t : ℝ) := log (1+t) - log (1-t) - odds t

set_option maxHeartbeats 700000 in
theorem tail_deriv {t : ℝ} (l : 0 ≤ t) (u : t < 1) :
    HasDerivAt tail (2*t^8/((1+t)*(1-t))) t := by
  have d := hasDerivAt_id' t
  have h := ((d.add ((d.pow 3).div_const 3)).add ((d.pow 5).div_const 5)).add
    ((d.pow 7).div_const 7)
  have a : 0 < 1+t := by positivity
  have b : 0 < 1-t := by linarith
  unfold tail odds
  convert (((d.const_add 1).log a.ne').sub ((d.const_sub 1).log b.ne')).sub
    (h.const_mul 2) using 1
  norm_num
  field_simp
  ring

theorem odds_le {z : ℝ} (l : 0 ≤ z) (h : z < 1) :
    odds z ≤ log ((1+z)/(1-z)) := by
  have diff : DifferentiableOn ℝ tail (Icc 0 z) :=
    fun _ u => (tail_deriv u.1 (u.2.trans_lt h)).differentiableAt.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) z) diff.continuousOn
    (diff.mono interior_subset) (fun x hx => by
      obtain ⟨a,b⟩ : 0 ≤ x ∧ x ≤ z := interior_subset hx
      rw [(tail_deriv a (b.trans_lt h)).deriv]
      have : 0 < 1-x := by linarith
      positivity)
  have u := mono (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  rw [log_div (by positivity) (by linarith : 1-z ≠ 0)]
  rw [show tail 0 = 0 by norm_num [tail,odds],tail] at u
  exact sub_nonneg.mp u

def value : List ℝ → ℕ → ℝ → ℝ
  | [],_,_ => 0
  | a::l,k,z => a*z^k + value l (k+1) z

def prim : List ℝ → ℕ → ℝ → ℝ
  | [],_,_ => 0
  | a::l,k,z => a/(k+1)*z^(k+1) + prim l (k+1) z

theorem derivative (c : List ℝ) (z : ℝ) (k : ℕ) :
    HasDerivAt (prim c k) (value c k z) z := by
  induction c generalizing k with
  | nil =>
    rw [show prim [] k = fun _ => 0 from funext fun _ => by rw [prim],value]
    exact hasDerivAt_const _ _
  | cons a c ih =>
    have p := (((hasDerivAt_id' z).pow (k+1)).const_mul (a/((k:ℝ)+1))).add (ih (k+1))
    rw [show prim (a::c) k = fun t => a/((k:ℝ)+1)*t^(k+1) + prim c (k+1) t from
      funext fun _ => by rw [prim],value]
    convert p using 1
    norm_num
    field_simp

theorem cont (c : List ℝ) (k : ℕ) : Continuous (value c k) := by
  induction c generalizing k with
  | nil => exact continuous_const
  | cons a c ih =>
    rw [show value (a::c) k = fun z => a*z^k+value c (k+1) z from
      funext fun _ => by rw [value]]
    exact (continuous_const.mul (continuous_id'.pow k)).add (ih _)

#print axioms odds_le
#print axioms derivative

end
end PrimeWindows.Benchmark.SieveDigits
