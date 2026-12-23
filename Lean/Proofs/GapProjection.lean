module
public import GapInsertion

@[expose] public section


/-! The inner profile vanishes wherever the outer price is active.
Project away that profile before using the outer estimate. The residual
on inner rows is nonpositive, regardless of the chosen projection. -/
namespace PrimeWindows.Gap.Projection
open Finset
noncomputable section

def theta : ℝ := 0.587
def slope : ℝ := 0.707




def loss (v u f : ℝ) :=
  1.041293*((theta-1)*v+(1/theta-1)*u+f) +
  0.923859930*u+2.012223464*((1-slope)*v+(slope^2-slope)*u+slope*f)



theorem envelope {v u f : ℝ} (nv : 0 ≤ v) (nu : 0 ≤ u) (nf : 0 ≤ f) :
    loss v u f ≤ 0.15952747*v+1.23965617*u+2.463935*f := by
  unfold loss theta slope
  linarith only [nv,nu,nf]


#print axioms envelope

end
end PrimeWindows.Gap.Projection
