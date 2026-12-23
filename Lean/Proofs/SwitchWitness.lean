module
public import SwitchClipBound
public import ChenExact
public import Mathlib.Tactic.Primality

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


open TwinCharge
namespace Example
abbrev P : ℕ := 1596202367
abbrev X : ℕ := 1596202369
def factors : Finset ℕ := {17,19,23,29,31,239}
theorem prime : P.Prime := by
  unfold P
  primality (cert := .witnesses [
    .lucas {root := 7, primeFactors := [2,11,167,434459]},
    .lucas {root := 5, primeFactors := [2,83]},
    .lucas {root := 2, primeFactors := [2,41]},
    .lucas {root := 2, primeFactors := [2,217229]},
    .lucas {root := 2, primeFactors := [2,11,4937]},
    .lucas {root := 3, primeFactors := [2,617]},
    .lucas {root := 3, primeFactors := [2,7,11]}])
theorem factor_set : (P+2).primeFactors = factors := by
  have h : ∏ d ∈ factors, d = P+2 := by norm_num [P,factors]
  rw [←h]
  exact Nat.primeFactors_prod (by norm_num [factors])

theorem left_cut {p a b : ℕ} {v : ℝ} (z : 0<p) (y : 0<b)
    (s : v ≤ (a:ℝ)/b) (e : X^a ≤ p^b) : (X:ℝ)^v ≤ p := by
  have t := le_of_not_gt (mt (ChenCharge.below (x:=X) (q:=p) (a:=a) (by decide) z y).mp
    (not_lt.mpr e))
  have m := s.trans t
  have g : (1:ℝ)<X := by norm_num [X]
  have h := zero_lt_one.trans g
  rw [size,le_div_iff₀ (log_pos g),←log_rpow h] at m
  exact (log_le_log_iff (rpow_pos_of_pos h _) (by positivity)).mp m

theorem right_cut {p a b : ℕ} {v : ℝ} (z : 0<p) (y : 0<b)
    (s : (a:ℝ)/b ≤ v) (e : p^b < X^a) : (p:ℝ) < (X:ℝ)^v := by
  have m := lt_of_lt_of_le ((ChenCharge.below (x:=X) (q:=p) (a:=a) (by decide) z y).mpr e) s
  have g : (1:ℝ)<X := by norm_num [X]
  have h := zero_lt_one.trans g
  rw [size,div_lt_iff₀ (log_pos g),←log_rpow h] at m
  exact (log_lt_log_iff (by positivity) (rpow_pos_of_pos h _)).mp m

abbrev C := (trial X).orig
abbrev V := (trial X).next

theorem endpoints :
    C.a ≤ 17 ∧ 31 < C.b ∧ C.d ≤ 239 ∧ 239 < V.d := by
  change (max 1 (X:ℝ))^(0.12313:ℝ) ≤ 17 ∧ 31 < (max 1 (X:ℝ))^(0.163:ℝ) ∧
    (max 1 (X:ℝ))^(0.24589:ℝ) ≤ 239 ∧ 239 < (max 1 (X:ℝ))^(0.264:ℝ)
  rw [max_eq_right (by norm_num [X] : (1:ℝ) ≤ X)]
  refine ⟨?_,?_,?_,?_⟩
  · simpa using left_cut (p:=17) (a:=1) (b:=8) (v:=0.12313) (by decide) (by decide)
      (by norm_num) (by decide +kernel)
  · simpa using right_cut (p:=31) (a:=13) (b:=80) (v:=0.163) (by decide) (by decide)
      (by norm_num) (by decide +kernel)
  · simpa using left_cut (p:=239) (a:=1) (b:=4) (v:=0.24589) (by decide) (by decide)
      (by norm_num) (by decide +kernel)
  · simpa using right_cut (p:=239) (a:=5) (b:=19) (v:=0.264) (by decide) (by decide)
      (by norm_num) (by decide +kernel)

#print axioms prime
#print axioms endpoints
end Example

end
end Calculator.Switching
