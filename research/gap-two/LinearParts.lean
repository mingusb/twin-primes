import LinearCeiling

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

def component (X m i : ℕ) := phase X (size m) (slots m) (i+1) / forecast X

theorem split (X m : ℕ) :
    response X m = 2 * (∑ i ∈ range m, component X m i) / (slots m:ℝ) := by
  rw [response,circle,slots]
  simp only [component,slots,size,←sum_div,←mul_div_assoc,div_div,mul_comm (forecast X)]

theorem combine (X m : ℕ) (y : ℕ → ℝ) (b : ∀ i < m, y i ≤ component X m i) :
    2 * (∑ i ∈ range m, y i) / (slots m:ℝ) ≤ response X m := by
  rw [split]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i h => b i (mem_range.mp h)) (by norm_num))
    (Nat.cast_nonneg _)

theorem remaining (p : 2 ≤ m) :
    ∀ᶠ X : ℕ in atTop, ∀ (A : Finset ℕ) (y : ℕ → ℝ), A ⊆ range m →
      (∀ i ∈ A, y i ≤ component X m i) →
      -choose m/2 - (∑ i ∈ A, y i) ≤ ∑ i ∈ range m \ A, component X m i →
      0 < ((Soft.twins X).card:ℝ) := by
  filter_upwards [plan p] with X t A y a b h
  have s : -help m ≤ response X m := by
    rw [help,split,←neg_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have j := sum_le_sum b
    rw [←sum_sdiff a (f:=component X m)]
    linarith only [j,h]
  simpa only [neg_add_cancel,zero_mul] using t _ s

theorem trio :
    ∀ᶠ X : ℕ in atTop, (∀ i < 3, -0.73 ≤ component X 3 i) →
       0.002 * forecast X < (Soft.twins X).card := by
  filter_upwards [three_rule,eventually_gt_atTop 1] with X x w v
  have h := x _ (combine X 3 (fun _ => -0.73) v)
  norm_num [sum_range_succ,slots] at h
  linarith only [h,Moving.positive w]

#print axioms split
#print axioms combine
#print axioms remaining
#print axioms trio
end
end GapTwo.Linear
