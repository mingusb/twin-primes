import ConductorPrice

namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

open scoped Classical

def gHalf (N : ℕ) (t : ℝ) := ∑ d ∈ range N, term (V+t-4*log 2) uniform d

theorem half_scale (v : ℝ) : z (v - 4*log 2) = z v / 2 := by
  unfold z
  rw [show (v-4*log 2)/4=v/4-log 2 by ring,exp_sub,exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem term_cont (d : ℕ) : Continuous (fun v => term v uniform d) := by
  have h : Continuous (fun v => base v d) := by
    by_cases hd : factorsOf d
    · simp only [base,ite_eq_left hd]
      have a : Continuous z := by unfold z; fun_prop
      exact (continuous_const.div a (fun v => (zp v).ne')).rexp
    · simp only [base,ite_eq_right hd]
      exact continuous_const
  exact h.mul continuous_const

theorem gcont (N : ℕ) : Continuous (gHalf N) :=
  continuous_finsetSum _ (fun i _ => (term_cont i).comp
    (show Continuous (fun t => V+t-4*log 2) by fun_prop))

theorem integ (b : ℝ) (N : ℕ) {L : ℝ} (hL : h ≤ L) :
    IntervalIntegrable (polar b (gHalf N)) volume 0 L := by
  apply ContinuousOn.intervalIntegrable_of_Icc (h0.le.trans hL)
  unfold polar
  refine ContinuousOn.mul ?_ (gcont N).continuousOn
  refine ContinuousOn.mul (continuousOn_const.mul cutcont.continuousOn) ?_
  have f : Continuous (fun t => (1+eps*exp (-t/8))) := by fun_prop
  have g : Continuous (fun t => (U+t)^3) := by fun_prop
  exact f.continuousOn.div g.continuousOn
    (fun _ ht => (pow_pos (add_pos_of_pos_of_nonneg U0 ht.1) 3).ne')

def Upper (b : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → G (V+t-4*log 2) uniform/b ≤
    (V+t+eta-4*log 2+r*exp (-t/8))/4

theorem half_bound {b : ℝ} (hb : minB ≤ b) (hg : Upper b)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) : gHalf N t ≤ halfCap b t := by
  have hp : 0 < b := lt_of_lt_of_le (by norm_num [minB,delta,C]) hb
  refine le_trans ?_ (half hp (hg t ht))
  refine (converges _ _ size).sum_le_tsum _ (fun d _ => ?_)
  exact mul_nonneg (tame ..).1 (prod_nonneg (fun i hi => (unit (facts hi).2.1).1))

#print axioms half_bound
#print axioms integ
end
end PrimeWindows.Brun.Pole.Gu
