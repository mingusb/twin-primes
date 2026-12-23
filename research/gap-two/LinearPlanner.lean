import LinearExtension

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

variable {m X r : ℕ}

def offer (m : ℕ) := (0.5614:ℝ) * (size m:ℝ) * (1-Ladder.price (capRow m))

def choose (m : ℕ) := if 2 ≤ capRow m ∧ Ladder.price (capRow m) < 1
  then max (anchor m) (offer m) else anchor m

def help (m : ℕ) := choose m / (slots m:ℝ)

theorem alternate (p : 2 ≤ capRow m) (c : Ladder.price (capRow m) < 1) :
    ∀ᶠ X : ℕ in atTop, offer m / (slots m:ℝ) < (Soft.twins X).card / forecast X - response X m := by
  have i : 25*(capRow m+1) ≤ 6*(2*m+2) := by unfold capRow size at p ⊢; omega
  apply Ladder.lower p i
  have v : 0 < (slots m:ℝ) := by unfold slots;positivity
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right value_floor
      (by unfold size;positivity : 0 < (size m:ℝ))) (sub_pos.mpr c)) v

theorem chosen (p : 2 ≤ m) :
    ∀ᶠ X : ℕ in atTop, help m < (Soft.twins X).card / forecast X - response X m := by
  have z : ∀ᶠ X : ℕ in atTop, anchor m / (slots m:ℝ) <
      (Soft.twins X).card / forecast X - response X m := by
    filter_upwards [anchor_test p,eventually_gt_atTop 1] with X i x
    have b := (lt_div_iff₀ (Moving.positive x)).mpr (i _ le_rfl)
    linarith only [b]
  unfold help choose
  split
  next h =>
    rcases le_total (offer m) (anchor m) with t|t
    · rw [max_eq_left t]
      exact z
    · rw [max_eq_right t]
      exact alternate h.1 h.2
  · exact z

theorem plan (p : 2 ≤ m) :
    ∀ᶠ X : ℕ in atTop, ∀ s : ℝ, s ≤ response X m →
      (s+help m)*forecast X < (Soft.twins X).card := by
  filter_upwards [chosen p,eventually_gt_atTop 1] with X w x s h
  rw [←lt_div_iff₀ (Moving.positive x)]
  linarith only [w,h]

theorem plan_goal (p : 2 ≤ m)
    (v : ∀ N : ℕ, ∃ X ≥ N, -help m ≤ response X m) : Shared.Goal := by
  obtain ⟨n,y⟩ := eventually_atTop.mp (plan p)
  intro N
  obtain ⟨X,x,h⟩ := v (N+n)
  refine Screen.force (by omega : N ≤ X) ?_
  simpa only [neg_add_cancel,zero_mul] using y X (by omega) _ h

#print axioms alternate
#print axioms chosen
#print axioms plan
#print axioms plan_goal
end
end GapTwo.Linear
