module
public import StepIntegral

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

/-- Rational comparison functions for the Laplace integrals.
All checks below are polynomial identities over the reals. -/
structure Rule (j : ℕ) where
  R : ℝ → ℝ
  D : ℝ → ℝ
  deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt R (D x) x
  pos : ∀ x : ℝ, 0 ≤ x → 0 ≤ R x
  comparison : ∀ x : ℝ, 0 ≤ x → 1 ≤ (1+j*x)*R x + x^2*D x

def qt (a b c d x : ℝ) := 1 + a*x + b*x^2 + c*x^3 + d*x^4
def dq (a b c d x : ℝ) := a + 2*b*x + 3*c*x^2 + 4*d*x^3

theorem diff_qt (a b c d x : ℝ) :
    HasDerivAt (qt a b c d) (dq a b c d x) x := by
  have h := hasDerivAt_id' x
  convert ((((hasDerivAt_const x (1:ℝ)).add (h.const_mul a)).add
    ((h.pow 2).const_mul b)).add ((h.pow 3).const_mul c)).add
    ((h.pow 4).const_mul d) using 1
  · rfl
  norm_num [dq]
  ring

def make (j : ℕ) (P Q D E : ℝ → ℝ)
    (a : ∀ x, HasDerivAt P (D x) x) (b : ∀ x, HasDerivAt Q (E x) x)
    (p : ∀ x, 0 ≤ x → 0 ≤ P x) (q : ∀ x, 0 ≤ x → 0 < Q x)
    (k : ℝ) (hk : 0 ≤ k)
    (i : ∀ x, (1+j*x)*P x*Q x + x^2*(D x*Q x - P x*E x) - (Q x)^2 = k*x^9) :
    Rule j where
  R x := P x / Q x
  D x := (D x*Q x - P x*E x) / (Q x)^2
  deriv x hx := (a x).div (b x) (q x hx).ne'
  pos x hx := div_nonneg (p x hx) (q x hx).le
  comparison x hx := by
    have pos := q x hx
    have hi := i x
    have he : 0 ≤ k*x^9 := by positivity
    field_simp
    linarith only [hi,he]

def second : Rule 2 :=
  make 2 (qt 22 138 240 24) (qt 24 180 480 360) (dq 22 138 240 24) (dq 24 180 480 360)
    (diff_qt 22 138 240 24) (diff_qt 24 180 480 360)
    (by intro x hx; unfold qt; positivity)
    (by intro x hx; unfold qt; positivity)
    17280 (by norm_num) (by intro x; norm_num [qt,dq]; ring)

def third : Rule 3 :=
  make 3 (qt 25 180 360 24) (qt 28 252 840 840) (dq 25 180 360 24) (dq 28 252 840 840)
    (diff_qt 25 180 360 24) (diff_qt 28 252 840 840)
    (by intro x hx; unfold qt; positivity)
    (by intro x hx; unfold qt; positivity)
    60480 (by norm_num) (by intro x; norm_num [qt,dq]; ring)

end
end PrimeWindows.Brun.Pole
