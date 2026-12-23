module
public import GapBorder

@[expose] public section


/-! From the two disjoint sets of limiting squared norms to explicit
score bounds. The same input controls both normalizations. -/
namespace PrimeWindows.Gap.Schur
open Bare.Price Split
noncomputable section

def lowRow : Row :=
  ⟨0.00140741907,0.00111962366,0.00139660189,0.06770427053,0.04002914143⟩

def principal (vv vu uu : ℝ) :=
  0.00000399305105*vv-0.00001443156158*vu+0.00001020643568*uu

def discarded (v u f : ℝ) :=
  47.59617999181606*v+63.44979442260716*u+48.13423724703166*f

def unaltered (v u f : ℝ) :=
  47.41397767397687*v+63.92829712585109*u+48.67273075863209*f

theorem price_id (x y : ℝ) :
    change.eval x (x-y) = principal (x^2) (x*y) (y^2) ∧
    border fresh x (x-y) x (x-y) = discarded (x^2) (y^2) ((x-y)^2) ∧
    border source x (x-y) x (x-y) = unaltered (x^2) (y^2) ((x-y)^2) := by
  simp only [border,source,fresh,Head.eval,change,principal,discarded,unaltered]
  constructor
  · ring
  constructor <;> ring

theorem new_linear : linear lowRow + linear grid ≤ 128.4417320594 := by
  have a : expense lowRow.v lowRow.p ≤ 0.0569192549 :=
    Real.sqrt_le_iff.mpr (by norm_num [lowRow])
  have b : expense lowRow.u lowRow.q ≤ 0.0390358491 :=
    Real.sqrt_le_iff.mpr (by norm_num [lowRow])
  unfold linear
  linarith only [a,b,grid_bound.1,grid_bound.2]

def floorP : ℝ := 0.9553738169942951
def capOld : ℝ := 0.9553489640107765
def capNew : ℝ := 0.9553489291058854

structure Losses where
  v : ℝ
  u : ℝ
  f : ℝ
  l : ℝ
  q : ℝ
  v0 : 0 ≤ v
  u0 : 0 ≤ u
  f0 : 0 ≤ f
  vl : v ≤ lowRow.v+grid.v
  ul : u ≤ lowRow.u+grid.u
  fl : f ≤ lowRow.f+grid.f
  lc : l ≤ linear lowRow+linear grid
  qc : q ≤ Projection.loss v u f

def charged (s : Losses) :=
  0.95551662473790042-(s.l+s.q)/10^6-
    (0.000000417*0.266+45*0.0000000646+0.00012564/44)

theorem quadratic (s : Losses) : s.q ≤ 8.492635000393 := by
  have z := s.qc.trans (Projection.envelope s.v0 s.u0 s.f0)
  have a := s.vl
  have b := s.ul
  have c := s.fl
  simp only [lowRow,grid] at a b c
  linarith only [a,b,c,z]

theorem numerator (s : Losses) : floorP ≤ charged s := by
  unfold floorP charged
  linarith only [quadratic s,s.lc.trans new_linear]

theorem denominators (s : Losses) {j vv vu uu : ℝ}
    (old : j ≤ FiniteRows.ordinary)
    (a : vv ≤ 0.9999996643091280721933950)
    (b : 1.0371186296614240941626450 ≤ vu)
    (c : uu ≤ 1.2087457078396161907206750) :
    j+unaltered s.v s.u s.f/10^6 ≤ capOld ∧
    j+principal vv vu uu+discarded s.v s.u s.f/10^6 ≤ capNew := by
  have x := s.vl
  have y := s.ul
  have z := s.fl
  simp only [lowRow,grid] at x y z
  unfold FiniteRows.ordinary at old
  unfold unaltered principal discarded capOld capNew
  constructor <;> linarith only [old,a,b,c,x,y,z]

def oldRate : ℝ := 0.00002601456
def newRate : ℝ := 0.00002605109
def oldMass : ℝ := 0.000024525191
def newMass : ℝ := 0.000024559608

theorem scores :
    (1+oldRate)*(capOld+Bare.ε) < floorP-Bare.ε ∧
    (1+newRate)*(capNew+Bare.ε) < floorP-Bare.ε ∧
    1.013365524*oldMass+2*Bare.ε < floorP-capOld ∧
    price*newMass+2*Bare.ε < floorP-capNew := by
  norm_num [price,newMass,oldMass,floorP,Bare.ε,capOld,capNew,newRate,oldRate]

theorem gain :
    3.943*0.0000062278165 < newMass ∧
    Renewal.limitCost < newMass ∧ Renewal.allowanceRate < newRate ∧
    Renewal.fixedRate < oldRate ∧ Renewal.fixedCost < oldMass := by
  norm_num [newMass,oldMass,newRate,oldRate,Renewal.limitCost,Renewal.allowanceRate,
    Renewal.fixedRate,Renewal.fixedCost]

#print axioms price_id
#print axioms numerator
#print axioms denominators
#print axioms scores
#print axioms gain

end
end PrimeWindows.Gap.Schur
