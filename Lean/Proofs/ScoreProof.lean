module
public import IntegralScores

@[expose] public section


/-! A direct calculation on the five convolution integrals with separate
bounds for numerator, denominators and losses on deleted translates. -/
namespace PrimeWindows.Gap.Recompute
open Split Schur FiniteRows
noncomputable section
set_option maxHeartbeats 1900000

set_option maxRecDepth 4500
attribute [local irreducible] integralLoss adjusted value0 value1

theorem enclosure (s : Losses) :
    0.95537383807583 ≤ adjusted s ∧
    (0 < value0 s ∧ value0 s ≤ 0.95534898496820) ∧
    (0 < value1 s ∧ value1 s ≤ 0.95534895006331) := by
  have den := denominators s (le_refl FiniteRows.ordinary) (le_refl _) (le_refl _) (le_refl _)
  unfold capOld capNew FiniteRows.ordinary at den
  have h := coarse_data
  have n := s.lc.trans new_linear
  have q := quadratic s
  unfold value0 value1 adjusted Bare.ε
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · linarith only [n,q,direct.1]
  · unfold unaltered
    linarith only [s.v0,s.u0,s.f0,h.1]
  · linarith only [den.1,h.2.1]
  · unfold principal discarded
    linarith only [s.v0,s.u0,s.f0,h.1]
  · linarith only [den.2,h.2.1]

def evaluated0 := adjusted integralLoss / value0 integralLoss
def evaluated1 := adjusted integralLoss / value1 integralLoss

attribute [local irreducible] evaluated0 evaluated1
theorem scores_from_data :
    26.01468 < (evaluated0-1)*10^6 ∧
    26.05122 < (evaluated1-1)*10^6 ∧
    0.00002455973 < (adjusted integralLoss - value1 integralLoss)/1.013366659 - 6*7/10^14 := by
  obtain ⟨p,⟨x,y⟩,z,w⟩ := enclosure integralLoss
  have h : 1.00002601468 < evaluated0 := by rw [evaluated0,lt_div_iff₀ x]; linarith only [p,y]
  have k : 1.00002605122 < evaluated1 := by rw [evaluated1,lt_div_iff₀ z]; linarith only [p,w]
  exact ⟨by linarith only [h],by linarith only [k],by rw [lt_sub_iff_add_lt, lt_div_iff₀ (by norm_num : (0:ℝ) < 1.013366659)]; linarith only [p,w]⟩

theorem saved_fraction {G P : ℝ} (p : 1 < G) (g : G ≤ fullCharge)
    (u : evaluated0 ≤ P) : (G-P)/(G-1) < 0.9999680863 := by
  have h := scores_from_data.1
  have l : fullCharge - 1 < 0.815157 := insertion.2
  apply (div_lt_iff₀ (sub_pos.mpr p)).mpr
  linarith only [l,g,h,u]

theorem saved : (fullCharge-evaluated0)/(fullCharge-1) < 0.9999680863 := by
  refine saved_fraction ?_ le_rfl le_rfl
  have t : 2 < Real.log 34 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 34)]
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_three,Real.exp_pos 1]
  unfold fullCharge
  linarith only [t]

#print axioms scores_from_data
#print axioms saved
end
end PrimeWindows.Gap.Recompute
