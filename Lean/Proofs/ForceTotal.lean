module
public import ForceWindow

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


theorem gross_sum (h : Late x) (early : err (cutoff x) ≤ 1)
    (c : H.card = 34) (v : Visible (allPrimes x) R F) :
    (∑ i ∈ R, ∑ j ∈ R, |avgChannel (allPrimes x) (F i) (F j)|) ≤
      (20*Erase.scale x)^34*2 := by
  let P := allPrimes x
  have t : (∏ p ∈ P, gross H p) ≤ (∏ p ∈ P, cleanTotal H p) *
      (1 + (1:ℝ)/cutoff x)^3675 := by
    refine (less (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun p i => bound_gross H c (ends_rough i).2.2)).trans ?_
    rw [prod_mul_distrib,prod_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (prod_nonneg (fun p i =>
        zero_le_one.trans (stars _ (ends_rough i).2.2.two_le))) (sparse h.low h.ok) _)
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => clean_nonneg _ _)
  have d := fullNet (twice v) price (fun _ _ => abs_nonneg _)
  rw [sum_product] at d
  simp only [avgChannel,abs_prod]
  have b : (1+(1:ℝ)/cutoff x)^3675 ≤ 2 := by
    exact le_trans (sub_le_iff_le_add.mp early) (by norm_num)
  exact d.trans (t.trans (mul_le_mul (cleanBound c h.ok h.lg) b
    (by positivity) (by positivity)))

theorem sample_budget (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x)
    (c : H.card = 34) (a : ℕ) (v : Visible (allPrimes x) R F)
    (z : ∀ i ∈ R, (↑(num (occupied (allPrimes x) (F i))):ℝ) ≤ ceiling x)
    (early : err (cutoff x) ≤ 1) (hf : p ∈ allPrimes x) (d : ℕ)
    (ni : ∀ i ∈ R, F i p = none) :
    (∑ i ∈ R, ∑ j ∈ R, |conditioned φ x a p d (F i) (F j)|) ≤
    meshCost x L + (20*Erase.scale x)^34*2/p := by
  let P := allPrimes x
  let g := fun i => cost P (F i)
  have loc (i : ℕ) (hi : i ∈ R) (j : ℕ) (hj : j ∈ R) :
      |conditioned φ x a p d (F i) (F j)| ≤
        RootBasis.fee x L*(g i*g j)+|avgChannel P (F i) (F j)| / p := by
    have w := forced_window h l u a (F i) (F j) hf d (ni i hi) (ni j hj)
    have b := abs_sub_le (conditioned φ x a p d (F i) (F j)) (avgChannel P (F i) (F j)/p) 0
    rw [sub_zero,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)] at b
    exact b.trans (add_le_add w le_rfl)
  have r := sum_le_sum fun i hi => sum_le_sum (loc i hi)
  simp only [sum_add_distrib,← Finset.sum_div] at r
  refine r.trans (add_le_add ?_ (div_le_div_of_nonneg_right (gross_sum h early c v) (by positivity)))
  simp only [← mul_sum,← sum_mul]
  have k : 0 ≤ RootBasis.fee x L := by
    have hl := l.1
    unfold RootBasis.fee
    positivity
  refine le_trans ?_ (fee_bound h l.1)
  have y : 0 ≤ ∑ i ∈ R, g i := sum_nonneg fun i _ => pow_nonneg (by norm_num) _
  rw [← pow_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y (total_cost c h.ok h.lg v z) 2) k

#print axioms sample_budget

end
end PrimeWindows.Gap.Frequency
