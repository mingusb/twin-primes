module
public import TableMoments

@[expose] public section


/-! Unconditional recalculation of the scalar certificate, from the
integer entries up to the two ratios. These expressions are finite
real numbers. A separate transfer theorem handles sieve measures. -/
namespace PrimeWindows.Gap.Recompute
open Split Schur FiniteRows
noncomputable section
set_option maxHeartbeats 2000000

def J := (signed + 1.00001*fees + tails)/10^6

theorem boundsJ : 0.95 ≤ J ∧ J ≤ ordinary := by
  unfold J signed fees tails ordinary
  rw [totals.2.2.1,totals.2.2.2]
  norm_num

def numeratorValue := charged losses - Bare.ε
def ordinaryValue := J + unaltered V U F / 10^6 + Bare.ε
def revisedValue := J +
  principal 0.9999996643091280721933950 1.0371186296614240941626450 1.2087457078396161907206750 +
  discarded V U F / 10^6 + Bare.ε

attribute [local irreducible] V U F J numeratorValue
set_option maxRecDepth 6000
theorem ranges :
    floorP-Bare.ε ≤ numeratorValue ∧
    (0 < ordinaryValue ∧ ordinaryValue ≤ capOld+Bare.ε) ∧
    (0 < revisedValue ∧ revisedValue ≤ capNew+Bare.ε) := by
  have c := denominators losses boundsJ.2 (le_refl _) (le_refl _) (le_refl _)
  refine ⟨by unfold numeratorValue; exact sub_le_sub charges.2.2 le_rfl,⟨?_,add_le_add c.1 le_rfl⟩,
      ⟨?_,add_le_add c.2 le_rfl⟩⟩
  · have hv : 0 ≤ V := losses.v0
    have hu : 0 ≤ U := losses.u0
    have hf : 0 ≤ F := losses.f0
    unfold ordinaryValue unaltered Bare.ε
    linarith only [boundsJ.1,hv,hu,hf]
  · have hv : 0 ≤ V := losses.v0
    have hu : 0 ≤ U := losses.u0
    have hf : 0 ≤ F := losses.f0
    unfold revisedValue principal discarded Bare.ε
    linarith only [boundsJ.1,hv,hu,hf]

attribute [local irreducible] ordinaryValue revisedValue

def score0 := numeratorValue / ordinaryValue
def score1 := numeratorValue / revisedValue

theorem rates : 1.00002601456 < score0 ∧ 1.00002605109 < score1 := by
  obtain ⟨p,⟨a,b⟩,c,d⟩ := ranges
  rw [score0,score1,lt_div_iff₀ a,lt_div_iff₀ c]
  have r := scores.1
  have s := scores.2.1
  unfold oldRate at r
  unfold newRate at s
  constructor <;> linarith only [p,b,d,r,s]

attribute [local irreducible] score0 score1

theorem margins :
    26.01456 < (score0-1)*10^6 ∧ 26.05109 < (score1-1)*10^6 ∧
    1.013365524*0.000024525191 < numeratorValue-ordinaryValue ∧
    1.013366659*0.000024559608 < numeratorValue-revisedValue := by
  have c := scores.2.2.1
  have d := scores.2.2.2
  unfold oldMass at c
  unfold price newMass at d
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [c,d,rates.1,rates.2,ranges.1,ranges.2.1.2,ranges.2.2.2]

theorem loss {G : ℝ} (pos : 1 < G) (cap : G ≤ 34*0.4996*Real.log 34/33) :
    (G-score0)/(G-1) < 0.999968087 :=
  loss_share pos cap (by unfold oldRate; linarith only [rates.1])

def fullCharge : ℝ := 34*0.4996*Real.log 34/33

theorem lossFull : (fullCharge-score0)/(fullCharge-1) < 0.999968087 := by
  refine loss ?_ le_rfl
  have t : 2 < Real.log 34 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 34)]
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_three,Real.exp_pos 1]
  unfold fullCharge
  linarith only [t]

#print axioms margins
#print axioms lossFull
end
end PrimeWindows.Gap.Recompute
