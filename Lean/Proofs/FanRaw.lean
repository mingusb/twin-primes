module
public import FanLaplace

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


def ix (p : Point) : V 5 := ![p.a,p.b,p.c,p.d,p.e]
def rawmat (r s t u v : Point) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (fun i j => ![ix r,ix s,ix t,ix u,ix v] j i)

set_option maxRecDepth 4000
theorem det_exact (r s t u v : Point) :
    |(rawmat r s t u v).det| = (det5 r s t u v:ℝ) := by
  rw [expand]
  unfold det5
  dsimp only
  rw [Nat.cast_natAbs, Int.cast_abs]
  push_cast
  rfl

def castSix (L : ℕ) (T : Fin 6 → Point) (i : Fin 6) : V 5 := xy L (T i)
theorem scaleDet (p q r s t u : Point) (L : ℕ) :
    |(columns (castSix L ![p,q,r,s,t,u])).det| =
      (det5 (shift q p) (shift r p) (shift s p) (shift t p) (shift u p):ℝ) / (L:ℝ)^5 := by
  have eq : columns (castSix L ![p,q,r,s,t,u]) = (L:ℝ)⁻¹ •
      rawmat (shift q p) (shift r p) (shift s p) (shift t p) (shift u p) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xy,ix,rawmat,columns,shift,castSix,inv_mul_eq_div,sub_div]
  rw [eq, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_inv,
    Nat.abs_cast, det_exact, inv_pow, inv_mul_eq_div]
