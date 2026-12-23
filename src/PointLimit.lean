import SurvivalLimit

/-! One pass earns w, one failure costs one point.
The rule only applies to candidates passing the loose cutoff. -/
namespace ShiftTest
open Filter Topology Finset
noncomputable section

def scoreMean (w : ℝ) (X : ℕ) := (w+1) * survival X - 1

/-- The score has the advertised per-candidate meaning. By convention
the score is −1 on an empty pool. Its total there is zero. -/
theorem score_total (w : ℝ) (X : ℕ) :
    (∑ p ∈ looseRows X, if p ∈ strictRows X then w else -1) =
      scoreMean w X * (looseRows X).card := by
  have e (p : ℕ) :
      (if p ∈ strictRows X then w else -1) =
      (if p ∈ strictRows X then w+1 else 0)-1 := by split <;> ring
  simp only [e]
  rw [sum_sub_distrib,sum_ite_mem,inter_eq_right.mpr (strict_subset X),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  by_cases z : (looseRows X).card = 0
  · have t := card_le_card (strict_subset X)
    rw [z] at t
    simp [z,show (strictRows X).card = 0 by omega]
  rw [scoreMean,survival,sub_mul,mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast z)]
  ring

theorem unique_reward (w : ℝ) : (w+1)*(1/20)-1 = 0 ↔ w = 19 := by
  constructor <;> intro h <;> linarith

theorem affine_rate {a : ℝ} (ha : 0 < a) (b : ℝ) :
    limsup (fun X => a * survival X + b) atTop =
      a * limsup survival atTop + b := by
  let g : ℝ ≃o ℝ := (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight b)
  have lo := isCoboundedUnder_le_of_le (atTop : Filter ℕ) survival_nonneg
  have hi := isBoundedUnder_of_eventually_le (f:=atTop) (Eventually.of_forall survival_le_one)
  have ghi : ∀ X, g (survival X) ≤ g 1 := fun X => g.monotone (survival_le_one X)
  have glo : ∀ X, g 0 ≤ g (survival X) := fun X => g.monotone (survival_nonneg X)
  exact (g.limsup_apply hi lo (isBoundedUnder_of_eventually_le (Eventually.of_forall ghi))
    (isCoboundedUnder_le_of_le atTop glo)).symm

theorem score_limit : limsup (scoreMean 19) atTop = 20 * limsup survival atTop - 1 := by
  unfold scoreMean
  simp only [show (19:ℝ)+1=20 by norm_num,sub_eq_add_neg]
  exact affine_rate (by norm_num) (-1)

theorem score_iff :
    0 ≤ limsup (scoreMean 19) atTop ↔ 1/20 ≤ limsup survival atTop := by
  rw [score_limit]
  constructor <;> intro h <;> linarith

theorem ordinary_score {r : ℝ} (h : Tendsto survival atTop (𝓝 r)) :
    Tendsto (scoreMean 19) atTop (𝓝 (20*r-1)) := by
  unfold scoreMean
  rw [show (19:ℝ)+1=20 by norm_num]
  exact (h.const_mul 20).sub_const 1

/-- The rounded estimates already leave a strict margin at zero. -/
theorem no_twins_score {M : ℕ → ℝ} (f : FifthInput M) (c : CloseInput M)
    (last : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    limsup (scoreMean 19) atTop < -(11/900) := by
  have h := limit_cap (by norm_num) (lower_from_fifth f) c last
  rw [le_div_iff₀ (by norm_num)] at h
  rw [score_limit]
  linarith only [h,coefficient]

theorem score_target {M : ℕ → ℝ} (f : FifthInput M) (c : CloseInput M)
    (h : -(11/900) ≤ limsup (scoreMean 19) atTop) :
    PaperLib.Nat.TwinPrimeConjecture := by
  by_contra last
  exact (no_twins_score f c last).not_ge h

theorem zero_limit {M : ℕ → ℝ} (f : FifthInput M) (c : CloseInput M)
    (h : Tendsto (scoreMean 19) atTop (𝓝 0)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply score_target f c
  rw [h.limsup_eq]
  norm_num

/-- For L ≥ 1.62 m and A ≤ 0.08001 m, this is the exact condition on
a reward w to force a strictly negative score if only A survives.
This statement optimizes the two numerical bounds, not primes. -/
theorem safe_reward (w : ℝ) (hw : 0 ≤ w) :
    (∀ a l : ℝ, 0 ≤ a → a ≤ 0.08001 → 1.62 ≤ l → (w+1)*a < l) ↔
      w < 17111/889 := by
  constructor
  · intro h
    linarith only [h 0.08001 1.62 (by norm_num) le_rfl le_rfl]
  · intro h a l _ ha hl
    linarith only [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ w+1),hl,h]

theorem integer_reward (w : ℕ) :
    (∀ a l : ℝ, 0 ≤ a → a ≤ 0.08001 → 1.62 ≤ l → ((w:ℝ)+1)*a < l) ↔
      w ≤ 19 := by
  rw [safe_reward _ (by positivity)]
  constructor
  · intro h
    by_contra! e
    have k : 20 ≤ (w:ℝ) := by exact_mod_cast (show 20 ≤ w by omega)
    linarith
  · intro h
    have k : (w:ℝ) ≤ 19 := by exact_mod_cast h
    linarith

#print axioms score_total
#print axioms unique_reward
#print axioms score_limit
#print axioms score_iff
#print axioms ordinary_score
#print axioms no_twins_score
#print axioms score_target
#print axioms zero_limit
#print axioms integer_reward
end
end ShiftTest
