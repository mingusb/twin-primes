module
public import GapEnergy154

@[expose] public section


/-! Price a double hit without first paying for the omitted profile.
The top principal block of the signed comparison is nonnegative.
Only seven entries outside that block occur in this calculation. -/
namespace PrimeWindows.Gap.Bare.Price
open Finset Classical Progression
noncomputable section

structure Border where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ

def source : Border :=
  ⟨-0.96490309298025,-0.06543179491096,0.25423909239866,0.12347093720547,
    113.27208098578846,-64.11710442333879,112.35408601007224⟩

def changed : Border :=
  ⟨-0.96460940794685,-0.06472652427115,0.25060692656794,0.12901790491381,
    113.11170040837028,-63.65716519660270,110.99692028105092⟩

def lower (m : Border) (y z v u : ℝ) :=
  y^2-z^2+2*(m.a*y*v+m.b*y*u+m.c*z*v+m.d*z*u)+m.e*v^2+2*m.f*v*u+m.g*u^2

def signed (y z v u : ℝ) := (y-v)^2 - (z-u)^2

def quad (a b c d e f v u y : ℝ) :=
  a*v^2 + 2*b*v*u + 2*c*v*y + d*u^2 + 2*e*u*y + f*y^2

def pivots (a b c d e f : ℝ) : Prop :=
  0 < a ∧ 0 < a*d-b^2 ∧ 0 ≤ (a*d-b^2)*(a*f-c^2)-(a*e-b*c)^2

theorem positive {a b c d e f : ℝ} (ok : pivots a b c d e f) (v u y : ℝ) :
    0 ≤ quad a b c d e f v u y := by
  obtain ⟨pa,pb,pc⟩ := ok
  apply le_of_mul_le_mul_left _ (mul_pos pa pb)
  rw [mul_zero]
  have eq : a * (a*d-b^2) * quad a b c d e f v u y =
      (a*d-b^2)*(a*v+b*u+c*y)^2 +
      ((a*d-b^2)*u+(a*e-b*c)*y)^2 +
      ((a*d-b^2)*(a*f-c^2)-(a*e-b*c)^2)*y^2 := by
    unfold quad
    ring
  rw [eq]
  exact add_nonneg (add_nonneg (mul_nonneg pb.le (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg pc (sq_nonneg _))

def test (m : Border) (C : ℝ) :=
  pivots (m.e-2-m.c^2) (m.f-m.c*(m.d-2)) (m.a+2)
    (m.g+2-(m.d-2)^2) m.b (C-1)

theorem pointwise {m : Border} {C : ℝ} (valid : test m C) (y z v u : ℝ) :
    2*signed y z v u - lower m y z v u ≤ C*y^2 := by
  have nonneg := positive valid v u y
  unfold quad at nonneg
  unfold signed lower
  linarith only [nonneg,sq_nonneg (z + m.c*v + (m.d-2)*u)]

theorem original : test source 1.013365524 := by
  norm_num [test,pivots,source]

theorem revised : test changed 1.013393385 := by
  norm_num [test,pivots,changed]

#print axioms pointwise
#print axioms original
#print axioms revised
end
end PrimeWindows.Gap.Bare.Price
