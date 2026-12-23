module
public import Mathlib.Algebra.Order.Floor.Semifield
public import MathlibNt.SieveTheory.LiuTrueLiPan
public import MathlibNt.SieveTheory.LiuPanPrincipalPNT

@[expose] public section


/-!
# Wu's real product endpoints

Wu (2004), printed p. 220, defines the prime count with `m * p ≤ y`
and `li(t) = ∫₂ᵗ du / log u`. The frozen Pan count has a natural endpoint.
These bridges retain the real argument of li and the coupled inverse residue.

The integral below is a total Lean expression. Analytic uses in this module
public import Mathlib.Algebra.Order.Floor.Semifield
require its argument to be at least 2; no convention across the singularity
at 1 is inferred from totalization.
-/

namespace Wu2004MeanValue

open Finset
open scoped BigOperators
open AnalyticNumberTheory.Sieve
open MathlibNt.SieveTheory.LiuWeight

noncomputable section

def wuLi (t : ℝ) : ℝ := liuLogarithmicIntegral 0 t

def scaledPrimeSet (y : ℝ) (d b m : ℕ) : Finset ℕ :=
  (range (⌊y / m⌋₊ + 1)).filter
    (fun p => p.Prime ∧ m * p ≡ b [MOD d])

def scaledPrimeCount (y : ℝ) (d b m : ℕ) : ℕ :=
  (scaledPrimeSet y d b m).card

def ebar (y : ℝ) (d b m : ℕ) : ℝ :=
  (scaledPrimeCount y d b m : ℝ) - wuLi (y / m) / Nat.totient d

theorem mem_scaledPrimeSet {y : ℝ} {d b m p : ℕ}
    (hy : 0 ≤ y) (hm : 0 < m) :
    p ∈ scaledPrimeSet y d b m ↔
      p.Prime ∧ (m : ℝ) * p ≤ y ∧ m * p ≡ b [MOD d] := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [scaledPrimeSet, mem_filter, mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (div_nonneg hy hmR.le)]
  rw [le_div_iff₀ hmR]
  simp only [mul_comm (p : ℝ) (m : ℝ)]
  tauto





theorem wuLi_sub_frozen (t : ℝ) :
    wuLi t = liuLogarithmicIntegral (2 / Real.log 2) t - 2 / Real.log 2 := by
  simp [wuLi, liuLogarithmicIntegral]






end
end Wu2004MeanValue