import RoundingProof
import Truncation

/-! The aggregate numbers from Lemma 3.1079 suffice. We can drop
the 252 individual values from the score calculation. The comparison
is against the old score targets, with the coarser inputs throughout. -/
namespace PrimeWindows.Gap.Recompute
open FiniteRows Schur
noncomputable section

def pad : ℝ := 1.00000101
def coarse : ℝ := (954960.14 + pad*(30.61+0.99+0.48) + tails) / 10^6
def refund : ℝ := (0.000000417*0.266+45*0.0000000646+0.00012564/44)-0.000005852295

theorem precision {x y : ℝ} (nonneg : 0 ≤ x) (trace : 0.999999*x ≤ y) :
    x ≤ pad*y := by
  unfold pad
  linarith only [nonneg,trace]

theorem rounded {u v w j : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (s : 0.999999*u ≤ 17.740+12.865)
    (r : 0.999999*v ≤ 0.859+0.123)
    (a : 0.999999*w ≤ 0.2725+0.2071)
    (total : 10^6*j ≤ 953429.466+1530.669+u+v+w+tails) : j ≤ coarse := by
  have b := precision hu s
  have c := precision hv r
  have d := precision hw a
  unfold coarse pad
  unfold pad at b c d
  linarith only [b,c,d,total]

theorem coarse_data :
    0.95499635256365 < coarse ∧ coarse ≤ 0.954996352563651 ∧
    0.00000002108154 < refund := by
  norm_num [coarse,pad,tails,refund]

def adjusted (s : Losses) : ℝ :=
  0.95551662473790042-(s.l+s.q)/10^6-truncated inner outer late-Bare.ε
def value0 (s : Losses) := coarse+unaltered s.v s.u s.f/10^6+Bare.ε
def value1 (s : Losses) := coarse +
  principal 0.9999996643091280721933950 1.0371186296614240941626450 1.2087457078396161907206750 +
  discarded s.v s.u s.f/10^6+Bare.ε

theorem comparisons (s : Losses) :
    1.00002601468*value0 s < adjusted s ∧
    1.00002605122*value1 s < adjusted s ∧
    1.013366659*0.00002455973 < adjusted s - value1 s := by
  have n := numerator s
  have den := denominators s (le_refl FiniteRows.ordinary) (le_refl _) (le_refl _) (le_refl _)
  have v := direct.1
  have j := coarse_data.2.1
  unfold charged floorP at n
  unfold adjusted value0 value1 Bare.ε
  unfold capOld capNew FiniteRows.ordinary at den
  constructor
  · linarith only [n,den.1,j,v]
  constructor <;> linarith only [n,den.2,j,v]

theorem certified : 1.00002601468*value0 losses < adjusted losses ∧
    1.00002605122*value1 losses < adjusted losses ∧
    1.013366659*0.00002455973 < adjusted losses - value1 losses :=
  comparisons losses

theorem ratio (s : Losses) :
    26.01456 < (adjusted s / value0 s-1)*10^6 ∧
    26.05109 < (adjusted s / value1 s-1)*10^6 ∧
    (fullCharge-adjusted s/value0 s)/(fullCharge-1) < 0.999968087 := by
  have a : 0 < value0 s := by
    unfold value0 unaltered Bare.ε
    linarith only [s.v0,s.u0,s.f0,coarse_data.1]
  have b : 0 < value1 s := by
    unfold value1 principal discarded Bare.ε
    linarith only [s.v0,s.u0,s.f0,coarse_data.1]
  have p := (lt_div_iff₀ a).mpr (comparisons s).1
  have q := (lt_div_iff₀ b).mpr (comparisons s).2.1
  refine ⟨by linarith only [p],by linarith only [q],?_⟩
  have t : 2 < Real.log 34 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 34)]
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_three,Real.exp_pos 1]
  exact loss_share (by unfold fullCharge; linarith only [t]) le_rfl
    (by unfold oldRate; linarith only [p])

#print axioms certified
#print axioms ratio
end
end PrimeWindows.Gap.Recompute
