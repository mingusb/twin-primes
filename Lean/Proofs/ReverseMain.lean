module
public import ReverseLevel

@[expose] public section


/-! Lower bound for starts n that survive the first sieve and for
which n+2 is prime. The real multiplier is independent of the auxiliary
integer used to make the original Rosser main term reusable. -/
namespace GapTwo.Left
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Real Filter Classical
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section

variable {r a b : ℝ}

theorem moved_limit (hr : 0 < r) (ha : 6/11 < a) (u : a ≤ 5/8) (B : ℝ) :
    Tendsto (fun X : ℕ =>
      Barrier.W (Ordinary.endpoint (auxSize X r)) * log X *
        (jr1965f (ratio (auxSize X r) a) - correction (auxSize X r) a B) *
        (((primes X).card:ℝ) * log X / X)) atTop (𝓝 (2*c₂*(coefficient a/r))) := by
  have l := (product_limit.mul (factor_limit (by linarith : 0 < a) B)).comp (height_limit hr)
  have g := (l.div (height_ratio hr) hr.ne').mul band_limit
  rw [mul_one,coefficient_eq ha u,mul_div_assoc] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 1,(height_limit hr).eventually (eventually_gt_atTop 1)]
    with X x y
  have xl := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have yl := Real.log_pos (by exact_mod_cast y : 1 < (height X r:ℝ))
  dsimp only [Pi.div_apply,Function.comp_apply,auxSize]
  field_simp




#print axioms moved_limit
end
end GapTwo.Left
