import PointLimit

/-! A nonnegative upper limiting score would force a positive proportion
of twins in arbitrarily distant windows, under both stated estimates. -/
namespace ShiftTest
open Filter
noncomputable section

/-- Exact accounting in a nonempty loose pool. No asymptotics. -/
theorem score_balance (X : ℕ) (h : 0 < (looseRows X).card) :
    (scoreMean 19 X + 1) * (looseRows X).card = 20 * ((T X:ℝ) + nearCount X) := by
  rw [scoreMean,sub_add_cancel,survival,mul_assoc,div_mul_cancel₀ _ (by positivity),strict_count]
  push_cast
  norm_num

/-- For any proposed score level s and share r, the excess in the hypothesis
pays for the remaining close products. The score need not ever reach s. -/
theorem share_from_score {M : ℕ → ℝ} (f : FifthInput M) (c : CloseInput M)
    {s r : ℝ} (h : s ≤ limsup (scoreMean 19) atTop)
    (room : r + balancedCoefficient / 1.62 < (s+1)/20) :
    ∃ᶠ X in atTop, 0 < M X ∧ 1.62*M X ≤ ((looseRows X).card:ℝ) ∧
      r * (looseRows X).card < (T X:ℝ) := by
  rw [score_limit] at h
  obtain ⟨y,lo,hi⟩ := exists_between (show r + balancedCoefficient / 1.62 <
      limsup survival atTop by linarith)
  have key := (div_lt_iff₀ (by norm_num : (0:ℝ)<1.62)).mp
    (show balancedCoefficient/1.62 < y-r by linarith only [lo])
  let ε := (y-r)*1.62 - balancedCoefficient
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨b,hb⟩ := f
  obtain ⟨k,hk⟩ := c ε he
  have pos : 0 < balancedCoefficient :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hy : 0 < y-r := by linarith
  have often := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le (atTop : Filter ℕ) survival_nonneg) hi
  apply ((often.and_eventually (eventually_ge_atTop b)).and_eventually
    (eventually_ge_atTop k)).mono
  rintro X ⟨⟨rate,ab⟩,ak⟩
  obtain ⟨p,m⟩ := hb X ab
  have v : 0 < ((looseRows X).card:ℝ) := lt_of_lt_of_le (by positivity) m
  rw [survival, lt_div_iff₀ v, strict_count,Nat.cast_add] at rate
  have u := hk X ak
  unfold ε at u
  exact ⟨p,m,by linarith only [rate,u,mul_le_mul_of_nonneg_left m hy.le]⟩

theorem zero_score_share {M : ℕ → ℝ} (f : FifthInput M) (c : CloseInput M)
    (h : 0 ≤ limsup (scoreMean 19) atTop) :
    ∀ b : ℕ, ∃ X > b, 11 * (looseRows X).card < 18000 * T X ∧
      0.00099 * M X < (T X:ℝ) := by
  have v := share_from_score (r:=11/18000) f c h (by
    have k : balancedCoefficient / 1.62 < 889/18000 :=
      (div_lt_iff₀ (by norm_num)).mpr (by linarith only [coefficient])
    linarith only [k])
  intro b
  obtain ⟨X,w,_,lb,k⟩ := frequently_atTop.mp v (b+1)
  refine ⟨X, w, ?_, by linarith only [lb,k]⟩
  have t : 11 * ((looseRows X).card:ℝ) < 18000 * (T X:ℝ) := by linarith only [k]
  exact_mod_cast t

#print axioms score_balance
#print axioms share_from_score
#print axioms zero_score_share
end
end ShiftTest
