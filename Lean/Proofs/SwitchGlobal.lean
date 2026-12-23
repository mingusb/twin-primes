module
public import SwitchScale

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


variable {a : Demand}





theorem normalized {δ : ℝ} (p : 0<δ) (k : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ v : ℝ, v ≤ x * (log x)^k →
      v/(log x)^(k+3) ≤ δ * forecast x := by
  have ll : Tendsto (fun x : ℕ => log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),ll.eventually (eventually_ge_atTop (1/δ))]
    with x h m
  intro v b
  have u : 0<log x := log_pos (by exact_mod_cast h)
  have q : 1 ≤ δ*log x := (div_le_iff₀' p).mp m
  apply le_trans _ (mul_le_mul_of_nonneg_left (scale x) p.le)
  rw [div_le_iff₀ (by positivity),pow_add]
  apply b.trans
  calc
    _ ≤ ((x:ℝ)*(log x)^k)*(δ*log x) := le_mul_of_one_le_right (by positivity) q
    _ = _ := by field_simp




end
end Calculator.Switching
