module
public import RenewalIntegral
public import CoarseScores

@[expose] public section


/-! Numerical inequalities with the integral column, rather than
a vector of assumed moment bounds, on the left-hand side. -/
namespace PrimeWindows.Gap.Recompute
open Split Schur Renewal Knots
noncomputable section
set_option maxHeartbeats 2000000

def integrals (m : Line → ℕ → ℝ) : Row :=
  ⟨cost m Line.v,cost m Line.u,cost m delta,
    Omitted.finalCost m Omitted.outer,Omitted.finalCost m Omitted.inner⟩

theorem inside_of_evidence {m : Line → ℕ → ℝ} (h : ValidInput m) :
    Inside (integrals m) lowRow := by
  obtain ⟨v,u,d⟩ := cap_first h
  exact ⟨v,u,⟨mul_nonneg (by positivity) (norm_nonneg m delta),d⟩,
    (Omitted.both_caps h).1,(Omitted.both_caps h).2⟩

def reduced : Row := integrals Buchstab.integral
theorem low_cost : Inside reduced lowRow := inside_of_evidence Buchstab.all

theorem five_integrals :
    cost Buchstab.integral Line.v ≤ 0.00140741907 ∧
    cost Buchstab.integral Line.u ≤ 0.00111962366 ∧
    cost Buchstab.integral delta ≤ 0.00139660189 ∧
    Omitted.finalCost Buchstab.integral Omitted.outer ≤ 0.06770427053 ∧
    Omitted.finalCost Buchstab.integral Omitted.inner ≤ 0.04002914143 :=
  ⟨low_cost.v.2,low_cost.u.2,low_cost.f.2,low_cost.p.2,low_cost.q.2⟩

def makeLoss {c g : Row} (a : Inside c lowRow) (b : Inside g grid) : Losses :=
  ⟨c.v+g.v,c.u+g.u,c.f+g.f,linear c+linear g,
   Projection.loss (c.v+g.v) (c.u+g.u) (c.f+g.f),
   add_nonneg a.v.1 b.v.1,add_nonneg a.u.1 b.u.1,add_nonneg a.f.1 b.f.1,
   add_le_add a.v.2 b.v.2,add_le_add a.u.2 b.u.2,add_le_add a.f.2 b.f.2,
   add_le_add a.lin b.lin,le_rfl⟩

def integralLoss := makeLoss low_cost panel_in

theorem original_targets :
    26.01456 < (adjusted integralLoss / value0 integralLoss-1)*10^6 ∧
    26.05109 < (adjusted integralLoss / value1 integralLoss-1)*10^6 ∧
    (fullCharge-adjusted integralLoss/value0 integralLoss)/(fullCharge-1) < 0.999968087 :=
  ratio integralLoss

theorem refined_targets :
    1.00002601468 * value0 integralLoss < adjusted integralLoss ∧
    1.00002605122 * value1 integralLoss < adjusted integralLoss ∧
    1.013366659*0.00002455973 < adjusted integralLoss - value1 integralLoss :=
  comparisons integralLoss

#print axioms five_integrals
#print axioms original_targets
#print axioms refined_targets
end
end PrimeWindows.Gap.Recompute
