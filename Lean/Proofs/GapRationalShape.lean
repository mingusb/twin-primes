module
public import GapRatioOrder
public import Mathlib.Data.Fin.VecNotation

@[expose] public section


/-! The coordinate profile, with its exponential removed. Length
is in units of 10^(-9). Multiplying the rational cubic by the two
linear factors gives a degree-four numerator over degree five. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section

open Knots

def coeffs (p : Cubic) (Y S : ℕ) : Fin 6 → ℕ :=
  let A := 10000*Y
  let B := 30502
  let c := p.c*S^3
  let b := p.b*S^2
  let a := p.a*S
  ![A*c,A*b+B*c,A*a+B*b,A*p.t+B*a,B*p.t,0]

def numer (p : Cubic) := coeffs p Y S

def denom : Fin 6 → ℕ :=
  let u := 10*Y^2
  let v := 1641*Y
  let w := 164
  ![u*S^3,3*u*S^2+v*S^3,3*u*S+3*v*S^2+w*S^3,
     u+3*v*S+3*w*S^2,v+3*w*S,w]

def scaled (p : Cubic) (Y S : ℕ) (t : ℝ) :=
  let x := (p.c:ℝ)*(S:ℝ)^3+t*((p.b:ℝ)*(S:ℝ)^2+t*((p.a:ℝ)*S+t*p.t))
  23680632001327476*(Y:ℝ)*(982*(10*(Y:ℝ)+t)+180*((Y:ℝ)+164*t))*x

def numR (p : Cubic) := scaled p Y S
def denR (t : ℝ) := 2*10^33*((Y:ℝ)+164*t)*(10*(Y:ℝ)+t)*(t+S)^3
def rational (p : Cubic) (x : ℝ) := (numR p x / denR x)^2

theorem expand_aux (p : Cubic) (x : ℝ) (Y S : ℕ) :
    scaled p Y S x = 23680632001327476*(Y:ℝ)*evalSix (coeffs p Y S) x := by
  simp [scaled,evalSix,coeffs,Fin.sum_univ_succ]
  ring

theorem expand_n (p : Cubic) (x : ℝ) :
    numR p x = 23680632001327476*(Y:ℝ)*evalSix (numer p) x :=
  expand_aux p x Y S

theorem expand_d (x : ℝ) : denR x = 2*10^33*evalSix denom x := by
  simp only [denR,evalSix,denom,Fin.sum_univ_succ]
  generalize S = s
  generalize Y = y
  norm_num
  ring

theorem den_pos {x : ℝ} (h : 0 ≤ x) : 0 < denR x := by
  unfold denR Y S
  positivity

theorem num_pos {x : ℝ} (h : 0 ≤ x) (p : Cubic) : 0 ≤ numR p x := by
  simp only [numR,scaled,Y,S]
  positivity

theorem falls {p : Cubic} (h : orderedPair (numer p) denom) {x y : ℝ}
    (hx : 0 ≤ x) (hy : x ≤ y) : rational p y ≤ rational p x := by
  apply pow_le_pow_left₀ (div_nonneg (num_pos (hx.trans hy) p) (den_pos (hx.trans hy)).le)
  rw [div_le_div_iff₀ (den_pos (hx.trans hy)) (den_pos hx),expand_n,expand_n,expand_d,expand_d]
  have a := opposite h hx hy
  have b := mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ 23680632001327476*Y*(2*10^33:ℝ) by positivity)
  linarith only [b]

theorem continuous {p : Cubic} {a b : ℝ} (h : 0 ≤ a) (l : a ≤ b) :
    ContinuousOn (rational p) (uIcc a b) := by
  rw [uIcc_of_le l]
  have hn : Continuous (numR p) := by unfold numR scaled; fun_prop
  have hd : Continuous denR := by unfold denR; fun_prop
  have hn' : ContinuousOn (numR p) (Icc a b) := hn.continuousOn
  exact (hn'.div hd.continuousOn (fun _ h' => (den_pos (h.trans h'.1)).ne')).pow 2

#print axioms expand_n
#print axioms expand_d
#print axioms falls

end
end PrimeWindows.Gap.Renewal
