import SieveSavings

/-! A direct four-fold Heath-Brown split for the singleton level in
Zhu, Lemma 6.1. All quantities are exponents to base x. All comparison
statements here are uniform on the entire stated interval in t. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section

def level (t ε : ℝ) := 1 - 3*t/2 - ε
def room (t ε : ℝ) := level t ε - t
def loss (ε : ℝ) := ε/1000

structure Range (t ε : ℝ) : Prop where
  positive : 0 < ε
  lower : 2/7 ≤ t
  upper : t ≤ 3/10-ε

variable {t ε : ℝ}

/-- Pascadi, Proposition 4.4, with parameter loss ε / 100.
The two residual levels come from well-factorability. -/
def Medium (t ε n : ℝ) :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = room t ε ∧
    a ≤ n - loss ε/100 ∧
    2*n+t+2*b ≤ 1-15*(loss ε/100) ∧
    2*n+5*t+2*b ≤ 2-40*(loss ε/100)

theorem medium (h : Range t ε) {n : ℝ} (l : loss ε ≤ n) (u : n ≤ 1/4) :
    Medium t ε n := by
  obtain ⟨p,q,r⟩ := h
  refine ⟨n-loss ε/2,room t ε-(n-loss ε/2),?_⟩
  unfold room level loss
  unfold loss at l
  refine ⟨by linarith,by linarith,by ring,by linarith,by linarith,by linarith⟩

/-- At most eight short pieces and at most three extra small divisors. -/
theorem small_part {I : Type} (A B : Finset I) (f g : I → ℝ)
    (p : 0 ≤ ε) (a : A.card ≤ 8) (b : B.card ≤ 3)
    (u : ∀ i ∈ A, f i ≤ loss ε) (v : ∀ i ∈ B, g i ≤ loss ε) :
    (∑ i ∈ A, f i) + (∑ i ∈ B, g i) ≤ 11 * loss ε := by
  have x := sum_le_sum u
  have y := sum_le_sum v
  rw [sum_const,nsmul_eq_mul] at x y
  have e : 0 ≤ loss ε := by unfold loss; positivity
  have l := mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ 8 by exact_mod_cast a) e
  have r := mul_le_mul_of_nonneg_right (show (B.card:ℝ) ≤ 3 by exact_mod_cast b) e
  linarith only [x,y,l,r]

/-- Maynard III, Proposition 5.4. The parameter m covers *all*
frozen factors. R is the prescribed prime, Q the remaining modulus.
The two displayed powers have slack even after changing x to x/M. -/
theorem three (h : Range t ε) {q m : ℝ} (l : q ≤ room t ε)
    (r : m ≤ 11*loss ε) :
    4*q+3*t ≤ 2*(1-m)-2*ε ∧ 3*q+4*t ≤ 2*(1-m)-2*ε := by
  obtain ⟨a,b,c⟩ := h
  unfold room level at l
  unfold loss at r
  constructor <;> linarith

theorem smooth (h : Range t ε) {q m : ℝ} (l : q ≤ room t ε)
    (r : m ≤ 11*loss ε) :
    q+t ≤ (2/3-1/20)*(1-m) ∧ q+t ≤ 1-m-1/3 := by
  obtain ⟨a,b,c⟩ := h
  unfold room level at l
  unfold loss at r
  constructor <;> linarith

theorem for_maynard (h : Range t ε) {q m : ℝ} (l : q ≤ room t ε)
    (r : m ≤ 11*loss ε) :
    let δ := q+t-(1-m)/2
    4*δ+ε ≤ t ∧ 2*δ+ε ≤ q/2 := by
  obtain ⟨a,b⟩ := three h l r
  dsimp only
  constructor <;> linarith only [a,b,h.positive]

#print axioms medium
#print axioms for_maynard

end
end PrimeWindows.FixedShift
