import TiltSpill

/-! All multiplicities, simultaneously. In the critical window r = c/L
the term from the smooth exceptions is O_c(1/L). -/
namespace GapTwo.Tilt
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def bound (r u : ℝ) := 5.6014 * exp u + 28*r*exp (2*u)

theorem split {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) (X : ℕ) :
    Soft.mass r X ≤ mass 4.001 r X + paid r X := by
  rw [Soft.mass,Tail.total,mass,paid,smooth,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  split
  next _ => exact le_add_of_nonneg_left (by unfold Thin.factor; positivity)
  next h =>
    rw [add_zero]
    unfold full at h
    exact pow_le_pow_of_le_one a b
      (show (Tail.hit (sample 4.001 X) (p+2)).card ≤ cardFactors (p+2)-1 by omega)

theorem total : ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1/2 →
    Soft.mass r X ≤ bound r (r*Drift.scale X) * Sharp.size X := by
  obtain ⟨Z,_,t⟩ := upper
  have f : Tendsto (height 4.001) atTop atTop :=
    tendsto_power (by norm_num : (0:ℝ)<1/4.001)
  filter_upwards [t,spill,f.eventually (eventually_ge_atTop Z)] with X v w x
  intro r a b
  refine (split a (by linarith) X).trans ((add_le_add
    (v 4.001 le_rfl x r a (by linarith)) (w r a b)).trans_eq ?_)
  rw [bound,←mul_assoc (2:ℝ) r]
  ring

theorem composite : ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1/2 →
    ((Soft.twins X).card:ℝ) - Every.score r X ≤ bound r (r*Drift.scale X) * Sharp.size X := by
  filter_upwards [total] with X g
  intro r a b
  rw [Every.geometric_eq]
  linarith only [g r a b, Nat.cast_nonneg (α:=ℝ) (Soft.twins X).card]

theorem critical {c : ℝ} (a : 0 ≤ c) {ε : ℝ} (b : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      Soft.mass (c / Drift.scale X) X ≤ (5.6014 * exp c + ε) * Sharp.size X := by
  have t := (tendsto_const_nhds (x:=c)).div_atTop Drift.scale_limit
  have w := ((t.const_mul 28).mul_const (exp (2*c)))
  simp only [mul_zero,zero_mul] at w
  filter_upwards [total,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    t.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    w.eventually (gt_mem_nhds b)] with X d l p e
  refine (d _ (div_nonneg a l.le) p.le).trans ?_
  rw [div_mul_cancel₀ _ l.ne',bound]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl e.le) (by unfold Sharp.size;positivity)

#print axioms total
#print axioms critical
end
end GapTwo.Tilt
