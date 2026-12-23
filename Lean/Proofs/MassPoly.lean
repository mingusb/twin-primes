module
public import StepEnvelope
public import TriplePrice

@[expose] public section


namespace Calculator.PatternMass
open Real MeasureTheory Set PrimeWindows.Triple
noncomputable section


/-- Polynomial primitive for the logarithm in product coordinates. -/
def P : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => P n t - t^(n+1)/((n:ℝ)+1)

def J {k : Type} [Field k] : ℕ → k → k
  | 0, _ => 0
  | n+1, t => J n t - t^(n+1)/((n:k)+1)^2

theorem P_zero (n : ℕ) : P n 0 = 0 := by
  induction n <;> simp [P, *]

theorem dP (n : ℕ) (z : ℝ) (hz : z < 1) :
    HasDerivAt (P n) ((z^n-1)/(1-z)) z := by
  induction n with
  | zero =>
    rw [show P 0 = fun _ => 0 by funext x; rw [P]]
    simpa using (hasDerivAt_const z (0:ℝ))
  | succ n ih =>
    have h := ih.fun_sub (((hasDerivAt_id' z).pow (n+1)).div_const ((n:ℝ)+1))
    change HasDerivAt (fun x => P n x-x^(n+1)/((n:ℝ)+1)) _ z
    convert h using 1
    push_cast
    simp only [mul_one]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have h₁ : 0 < 1-z := by linarith
    field_simp
    ring

theorem dJ {v : ℝ → ℝ} {x c : ℝ} (n : ℕ)
    (h : HasDerivAt v (v x*c) x) : HasDerivAt (fun t => J n (v t)) (P n (v x)*c) x := by
  induction n with
  | zero => simpa [J,P] using (hasDerivAt_const x (0:ℝ))
  | succ n ih =>
    change HasDerivAt (fun t => J n (v t) - (v t)^(n+1)/((n:ℝ)+1)^2) _ x
    convert ih.fun_sub (((h.pow (n+1)).div_const (((n:ℝ)+1)^2))) using 1
    push_cast
    rw [P]
    field_simp
    ring

theorem log_compare (n : ℕ) (hn : Even n) :
    MonotoneOn (fun z => P n z-log (1-z)) (Iio 1) := by
  have h (z : ℝ) (hz : z ∈ Iio (1:ℝ)) :
      HasDerivAt (fun z => P n z-log (1-z)) (z^n/(1-z)) z := by
    have hz' := sub_pos.mpr (mem_Iio.mp hz)
    convert (dP n z hz).fun_sub (((hasDerivAt_id' z).const_sub 1).log hz'.ne') using 1
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio _) _ (f':=fun z => z^n/(1-z))
  · exact fun z hz => (h z (interior_subset hz)).hasDerivWithinAt
  · exact fun z hz => div_nonneg (hn.pow_nonneg z)
      (sub_nonneg.mpr (mem_Iio.mp (interior_subset hz)).le)
  exact fun z hz => (h z hz).continuousAt.continuousWithinAt

theorem over (n : ℕ) (hn : Even n) {t : ℝ} (ht : 0 ≤ t) (hl : t < 1) :
    log (1-t) ≤ P n t := by
  have e := log_compare n hn (show (0:ℝ) ∈ Iio (1:ℝ) by simp) hl ht
  simpa [P_zero] using e

theorem under (n : ℕ) (hn : Even n) {t : ℝ} (ht : 0 ≤ t) :
    P n (-t) ≤ log (1+t) := by
  have l : -t < 1 := by linarith
  have e := log_compare n hn l (show (0:ℝ) ∈ Iio (1:ℝ) by simp) (neg_nonpos.mpr ht)
  change P n (-t) - log (1- -t) ≤ P n 0 - log (1-0) at e
  simpa [P_zero] using e

theorem cast_J (n : ℕ) (t : ℚ) : ((J n t : ℚ) : ℝ) = J n (t:ℝ) := by
  induction n with
  | zero => simp [J]
  | succ n ih => simp [J,ih]
