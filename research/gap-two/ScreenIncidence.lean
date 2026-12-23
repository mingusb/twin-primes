import ScreenProbeLimit

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (K V W)
def budgetMass (X : ℕ) := (span X:ℝ)^2 * forecast X
def testsAt (X : ℕ) := outer (modulus (corn X)) (bound X)
def tickets (X p : ℕ) := mask (testsAt X) (fun d => |mu d|) (p+2)

theorem budgetMass_ge {X : ℕ} (x : 1 < X) : forecast X ≤ budgetMass X := by
  have v : (1:ℝ) ≤ span X := Nat.one_le_cast.mpr (Nat.cast_pos.mp (span_pos X))
  exact le_mul_of_one_le_left (Moving.positive x).le (one_le_pow₀ v)

theorem budgetMass_bound : ∀ᶠ X : ℕ in atTop,
    ∀ u, bounded u → |hits (modulus (corn X)) (bound X) X u| ≤ budgetMass X := by
  have eg : exp (-eulerMascheroniConstant) < 2/3 := by
    rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    linarith only [one_half_lt_eulerMascheroniConstant,add_one_le_exp eulerMascheroniConstant]
  filter_upwards [subset_root,cap,sift_tests (by norm_num : (0:ℝ)<1/3),
    div_limit.eventually (gt_mem_nhds eg),eventually_gt_atTop 1,
    (Barrier.W_limit.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (lt_mem_nhds Thin.kpos)] with X s a t v x y u b
  have V₁ := (v01 ((Thin.good (by positivity : 0 ≤ (X:ℝ))).sub s)).1
  have f := Moving.positive x
  have c := f.trans_le (budgetMass_ge x)
  have w : 0 < W X := pos_of_mul_pos_left y (log_natCast_nonneg X)
  change ((primes X).card*V (corn X)^2)/(W X * budgetMass X) < 2/3 at v
  rw [div_lt_iff₀ (mul_pos w c)] at v
  have g : bound X ≤ X :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos ((Nat.one_le_floor_iff _).mpr (root_one X)))).trans
      (Nat.cast_le.mp (a.trans (rpow_le_self_of_one_le
       (Nat.one_le_cast.mpr x.le) (by norm_num))))
  have e := spare ((Thin.good (by positivity : 0 ≤ (X:ℝ))).sub s) g s
  have d : W X * |center (testsAt X) u| ≤ V (corn X) := by
    refine (mul_le_mul_of_nonneg_left (norm_center b _ _) w.le).trans ?_
    rw [show W X = V (Barrier.head X \ corn X) * V (corn X) from (prod_sdiff s).symm,
      mul_right_comm]
    exact mul_le_of_le_one_left V₁ e
  have h : |quoteAt (corn X) (bound X) X u| ≤ 2/3*budgetMass X := by
    rw [quoteAt,abs_mul,abs_mul,abs_of_nonneg V₁,abs_of_nonneg (Nat.cast_nonneg _)]
    apply le_of_mul_le_mul_left _ w
    have l := mul_le_mul_of_nonneg_right d (mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) (primes X).card) V₁)
    unfold testsAt at l
    linarith only [v,l]
  have z := (abs_sub_abs_le_abs_sub _ _).trans (t u b)
  linarith only [h,z,budgetMass_ge x]

theorem ticket_pos (X p : ℕ) : 0 ≤ tickets X p := by
  unfold tickets mask
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem ticket_total : ∀ᶠ X : ℕ in atTop, (∑ p ∈ sift X, tickets X p) ≤ budgetMass X := by
  filter_upwards [budgetMass_bound] with X h
  apply (le_abs_self _).trans
  exact h (fun d => |mu d|) (fun _ => (abs_abs _).le)

#print axioms budgetMass_bound
#print axioms ticket_pos
#print axioms ticket_total
end
end GapTwo.Screen
