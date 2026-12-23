import LinearErrors

namespace GapTwo.Linear
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
open GapTwo.Ladder Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

variable {k a : ℝ}

/-- Continuous cutoffs let the screen approach the fourth root. -/
def rad (X : ℕ) (k : ℝ) := Chen.edge X (1/k)
def baseSet (X : ℕ) (k : ℝ) := Barrier.head (rad X k)
def kept (X : ℕ) (k : ℝ) := admitted (modulus (baseSet X k)) X
def expected (X : ℕ) (k : ℝ) := (primes X).card * W (rad X k)
def ratio (X : ℕ) (k : ℝ) := ((kept X k).card : ℝ) / forecast X

theorem real_ratio (p : 0 < k) :
    Tendsto (fun X => expected X k / forecast X) atTop (𝓝 (exp (-eulerMascheroniConstant)*k)) := by
  have h := Chen.mass_ratio (by positivity : (0:ℝ)<1/k)
  simpa only [expected,rad,Chen.mass,one_div,div_inv_eq_mul,mul_comm (W _)] using h

def depthAt (X : ℕ) (k : ℝ) (a : ℝ) := log (height X a) / log (rad X k + 1)
def payoff (X : ℕ) (k : ℝ) (a B : ℝ) := jr1965f (depthAt X k a) - correction X a B

theorem scale_edge (p : 0 < k) :
    Tendsto (fun X => log (rad X k + 1) / log X) atTop (𝓝 (1/(k:ℝ))) := by
  have s : Tendsto (fun X => rad X k) atTop atTop :=
    Chen.growth (by positivity : (0:ℝ)<1/k)
  apply Ordinary.adjust _ s _ one_ne_zero
  · have q := Chen.y_ratio.const_mul (1/(k:ℝ))
    rw [mul_one] at q
    apply q.congr'
    filter_upwards with X
    rw [rad,Chen.elog,mul_div_assoc]
  · exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) s
  have t := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop s).const_add 1
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [s.eventually (eventually_gt_atTop 0)] with X n
  rw [add_div,div_self n.ne']

theorem depth_limit (p : 0 < k) (u : 0 < a) :
    Tendsto (fun X => depthAt X k a) atTop (𝓝 (a*k)) := by
  have g := (height_ratio u).div (scale_edge p) (by positivity)
  rw [div_div_eq_mul_div,div_one] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 1] with X x
  exact div_div_div_cancel_right₀
    (Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))).ne' _ _

theorem payoff_limit (p : 0 < k) (u : 0 < a) (B : ℝ) :
    Tendsto (fun X => expected X k / forecast X * payoff X k a B)
      atTop (𝓝 (exp (-eulerMascheroniConstant)*k * jr1965f (a*k))) := by
  have w := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (height_log u)).const_mul B
  have j := (continuousOn_jr1965f.continuousAt
    (Ioi_mem_nhds (by positivity : (0:ℝ) < a*k))).tendsto.comp (depth_limit p u)
  have t := (real_ratio p).mul (j.sub w)
  rw [mul_zero,sub_zero] at t
  exact t

theorem shorter (p : 0 < k) (u : 0 < a) (l : 2 < a*k) :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ baseSet X k, q < height X a := by
  filter_upwards [(depth_limit p u).eventually (lt_mem_nhds l)] with X x q i
  have y : 1 ≤ rad X k := Real.one_le_rpow (yp X).le (by positivity)
  have z := log_pos (by linarith only [y] : 1 < rad X k + 1)
  rw [depthAt,lt_div_iff₀ z] at x
  have m : rad X k + 1 < (height X a:ℝ) := by
    apply (log_lt_log_iff (by linarith only [y] : 0 < rad X k + 1) (Nat.cast_pos.mpr (by unfold height;omega))).mp
    linarith only [x,z]
  refine (Nat.cast_lt (α:=ℝ)).mp ?_
  exact lt_trans (lt_add_of_le_of_pos
    ((Barrier.head_iff (zero_le_one.trans y)).mp i).2.1 zero_lt_one) m

#print axioms real_ratio
#print axioms scale_edge
#print axioms depth_limit
#print axioms payoff_limit
#print axioms shorter
end
end GapTwo.Linear
