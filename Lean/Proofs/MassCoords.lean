module
public import MassPoly

@[expose] public section


namespace Calculator.PatternMass
open Real MeasureTheory Set PrimeWindows.Triple
noncomputable section


def odds {k : Type} [Field k] (t : k) := t/(1-t)

theorem odds_pos {t : ℝ} (l : 0 < t) (h : t < 1) : 0 < odds t :=
  div_pos l (by linarith)
theorem deriv_odds {t c : ℝ} (l : 0 < t) (h : t < 1) :
    HasDerivAt (fun x => c*odds x) (c*odds t*(1/(t*(1-t)))) t := by
  have h₁ := sub_pos.mpr h
  have d := hasDerivAt_id' t
  convert (d.div (d.const_sub 1) h₁.ne').const_mul c using 1
  · rfl
  unfold odds
  field_simp
  ring
theorem dlog {t : ℝ} (l : 0 < t) (h : t < 1) :
    HasDerivAt (fun x => log (odds x)) (1/(t*(1-t))) t := by
  have o := (odds_pos l h).ne'
  have q := deriv_odds (c:=1) l h
  simp only [one_mul] at q
  convert q.log o using 1
  field_simp

def column (n : ℕ) (c t : ℝ) :=
  log c*log (odds t)+J n (odds t/c)-J n (-odds t)
def top (n : ℕ) (c t : ℝ) := (log c+P n (odds t/c)-P n (-odds t))/(t*(1-t))
def endCol (n : ℕ) (t : ℝ) := J n (odds t)-(log (odds t))^2/2
def endTop (n : ℕ) (t : ℝ) := (P n (odds t)-log (odds t))/(t*(1-t))

theorem dcol (n : ℕ) (c : ℝ) {t : ℝ} (l : 0 < t) (h : t < 1) :
    HasDerivAt (column n c) (top n c t) t := by
  have d := dJ n (deriv_odds (c:=1/c) l h)
  have e := dJ n (deriv_odds (c:=-1) l h)
  simp only [neg_one_mul,one_div,inv_mul_eq_div] at e d
  convert (((dlog l h).const_mul (log c)).fun_add d).fun_sub e using 1
  · rfl
  unfold top
  ring

theorem dend (n : ℕ) {t : ℝ} (l : 0 < t) (h : t < 1) :
    HasDerivAt (endCol n) (endTop n t) t := by
  have d := dJ n (deriv_odds (c:=1) l h)
  simp only [one_mul] at d
  convert d.fun_sub (((dlog l h).pow 2).div_const 2) using 1
  · rfl
  unfold endTop
  ring

theorem pcont (n : ℕ) : Continuous (P n) := by
  induction n with
  | zero =>
    rw [show P 0 = fun _ => 0 by funext x; rw [P]]
    exact continuous_const
  | succ n ih =>
    rw [show P (n+1) = (fun x => P n x-x^(n+1)/((n:ℝ)+1)) by funext x; rw [P]]
    fun_prop

theorem compare {f g G : ℝ → ℝ} {a b : ℝ} (le : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (der : ∀ t ∈ Icc a b, HasDerivAt G (g t) t)
    (h : ∀ t ∈ Icc a b, f t ≤ g t) :
    (∫ t in Icc a b, f t) ≤ G b-G a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le le]
  rw [← uIcc_of_le le] at hc cg der
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt der cg.intervalIntegrable]
  exact intervalIntegral.integral_mono_on le hc.intervalIntegrable cg.intervalIntegrable h
