import SlidePower

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

variable {a : ℕ → ℝ} {η : ℝ} {N : ℕ}

def partialGain (N : ℕ) (a : ℝ) :=
  8 * ∑ j ∈ range N, (a/(4+a))^(2*j+1) / (2*(j:ℝ)+1)

theorem partial_le (N : ℕ) {v : ℝ} (p : 0 < v) : partialGain N v ≤ gain v := by
  have g := Real.hasSum_log_one_add (by positivity : (0:ℝ) ≤ v/2)
  have w := g.summable.sum_le_tsum (range N) (by intros;positivity)
  rw [g.tsum_eq] at w
  rw [partialGain,gain]
  refine le_trans (b:=4 * (∑ j ∈ range N, (2:ℝ) * (1/(2*j+1:ℝ)) *
    (v/2/(v/2+2))^(2*j+1))) (le_of_eq ?_) (mul_le_mul_of_nonneg_left w (by norm_num))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show v/2/(v/2+2) = v/(4+v) by field_simp;ring]
  ring

theorem partial_base {N : ℕ} (e : 0 < N) {v : ℝ} (p : 0 < v) (h : v ≤ 1) :
    1.6*v ≤ partialGain N v := by
  have t : partialGain 1 v ≤ partialGain N v :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono e)
      (fun _ _ _ => by positivity)) (by norm_num)
  apply le_trans _ t
  norm_num [partialGain]
  field_simp
  linarith only [h]

def certified (N : ℕ) (η a : ℝ) :=
  max (1.62186*a) (partialGain N a - η*a)

theorem table (m : Motion a) (e : 0 < η) (N : ℕ) :
    ∀ᶠ X : ℕ in atTop, 0 < certified N η (a X) ∧
      certified N η (a X)*forecast X < crowd (a X) X := by
  filter_upwards [m.small,lower m e,moving_floor m,eventually_gt_atTop 1] with X p b v x
  have r := Moving.positive x
  rw [certified,max_mul_of_nonneg _ _ r.le]
  exact ⟨lt_of_lt_of_le (mul_pos (by norm_num) p.1) (le_max_left _ _),max_lt v
    ((mul_le_mul_of_nonneg_right (sub_le_sub (partial_le N p.1) le_rfl) r.le).trans_lt b)⟩

theorem score (m : Motion a) (e : 0 < η) (N : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ rate (a X) X →
      (h * certified N η (a X) - burden (a X))*forecast X < (Soft.twins X).card := by
  filter_upwards [table m e N,hits_bound m,eventually_gt_atTop 1] with X t b x h y u
  have z := (mul_pos t.1 (Moving.positive x)).trans t.2
  rw [Quartic.rate,le_div_iff₀ z] at u
  linarith only [b.1,u,mul_le_mul_of_nonneg_left t.2.le y]

theorem table_test (m : Motion a) (e : 0 < η) (N : ℕ)
    (g : ∀ n : ℕ, ∃ X ≥ n, burden (a X) / certified N η (a X) ≤ rate (a X) X) : Shared.Goal :=
  pass ((amplify m (table m e N)).mono fun _ t => ⟨t.1,t.2.1⟩) g

#print axioms partial_le
#print axioms partial_base
#print axioms table
#print axioms score
#print axioms table_test
end
end GapTwo.Slide
