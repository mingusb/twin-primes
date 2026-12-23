module
public import MassCoords

@[expose] public section


namespace Calculator.PatternMass
open Real MeasureTheory Set PrimeWindows.Triple
noncomputable section


@[local fun_prop] lemma pc_at (n : ℕ) (z : ℝ) : ContinuousAt (P n) z := (pcont n).continuousAt

theorem common (n : ℕ) (hn : Even n) (a b v c : ℝ)
    (pa : 0 < a) (ab : a ≤ b) (le : b ≤ 1/3) (v₀ : 0 < v)
    (v₁ : v ≤ 1/3) (e : c = (1-v)/v) :
    mass ⟨a,b,fun _ => v⟩ ≤ log c*log (odds b/odds a) +
      J n (odds b/c) - J n (-odds b) - J n (odds a/c) + J n (-odds a) := by
  have pc : 2 ≤ c := by rw [e,le_div_iff₀ v₀]; linarith
  have hc : 0 < c := by linarith
  have oa := odds_pos pa (show a < 1 by linarith)
  have ob := odds_pos (pa.trans_le ab) (show b < 1 by linarith)
  rw [Real.log_div ob.ne' oa.ne']
  have vpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t ∧ t ≤ 1/3 := ⟨pa.trans_le ht.1,ht.2.trans le⟩
  refine le_trans (b:=column n c b-column n c a) ?_ (le_of_eq (by unfold column; ring))
  apply compare (g:=top n c) ab
  · intro t ht
    obtain ⟨p,h⟩ := vpos t ht
    have q : 0 < 1-t := by linarith
    apply ContinuousAt.continuousWithinAt
    dsimp
    fun_prop (disch := first | positivity | apply div_ne_zero <;> linarith | linarith)
  · intro t ht
    obtain ⟨p,h⟩ := vpos t ht
    have q : 0 < 1-t := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold top odds
    fun_prop (disch := first | positivity | linarith)
  · intro t ht
    obtain ⟨p,h⟩ := vpos t ht
    exact dcol n c p (by linarith)
  intro t ht
  obtain ⟨p,h⟩ := vpos t ht
  have td : 0 < 1-t := by linarith
  have po := odds_pos p (show t < 1 by linarith)
  have mo : odds t < 1 := (div_lt_one td).mpr (by linarith)
  have co : odds t/c < 1 := (div_lt_one hc).mpr (by linarith)
  have q : (1-t-v)/v = c*(1-odds t/c)/(1+odds t) := by
    have u : 0 < 1+odds t := by positivity
    rw [eq_div_iff u.ne']
    field_simp
    rw [e]
    unfold odds
    field_simp
    ring
  change log ((1-t-v)/v)/(t*(1-t)) ≤ _
  rw [q,Real.log_div (mul_pos hc (sub_pos.mpr co)).ne' (by positivity),
    Real.log_mul hc.ne' (sub_pos.mpr co).ne']
  exact div_le_div_of_nonneg_right (sub_le_sub
    (add_le_add le_rfl (over n hn (div_nonneg po.le hc.le) co))
    (under n hn po.le)) (mul_pos p td).le

theorem last (n : ℕ) (hn : Even n) (a b : ℝ) (pa : 0 < a)
    (ab : a ≤ b) (le : b ≤ 1/3) :
    mass ⟨a,b,id⟩ ≤ ((log (1/odds a))^2-(log (1/odds b))^2)/2 +
      J n (odds b) - J n (odds a) := by
  have vpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t ∧ t ≤ 1/3 := ⟨pa.trans_le ht.1,ht.2.trans le⟩
  simp only [one_div, Real.log_inv, neg_sq]
  refine le_trans (b:=endCol n b-endCol n a) ?_ (le_of_eq (by unfold endCol; ring))
  apply compare (g:=endTop n) ab
  · intro t ht
    obtain ⟨p,h⟩ := vpos t ht
    have q : 0 < 1-t := by linarith
    apply ContinuousAt.continuousWithinAt
    dsimp
    fun_prop (disch := first | positivity | apply div_ne_zero <;> linarith | linarith)
  · intro t ht
    obtain ⟨p,h⟩ := vpos t ht
    have q : 0 < 1-t := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold endTop odds
    fun_prop (disch := first | positivity | apply div_ne_zero <;> linarith | linarith)
  · intro t ht
    obtain ⟨p,h⟩ := vpos t ht
    exact dend n p (by linarith)
  intro t ht
  obtain ⟨p,h⟩ := vpos t ht
  have td : 0 < 1-t := by linarith
  have po := odds_pos p (show t < 1 by linarith)
  have mo : odds t < 1 := (div_lt_one td).mpr (by linarith)
  have q : (1-t-t)/t = (1-odds t)/odds t := by
    rw [eq_div_iff po.ne']
    unfold odds
    field_simp
  change log ((1-t-t)/t)/(t*(1-t)) ≤ _
  rw [q,Real.log_div (sub_pos.mpr mo).ne' po.ne']
  exact div_le_div_of_nonneg_right (sub_le_sub (over n hn po.le mo) le_rfl)
    (mul_pos p td).le
