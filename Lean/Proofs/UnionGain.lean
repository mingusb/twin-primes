module
public import UnionTicks
public import UnionIntegrals

@[expose] public section


namespace PrimeWindows.Regions.UnionPrice
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1300000


def deduction (a b q : ℕ) := ∫ p in region a b q, body p
def saving := deduction 420 1680 1680 + deduction 700 1440 1440 + 2*deduction 1440 1680 0

private theorem rounded {a b c : ℕ} {u v w : ℝ}
    (h : a+b+2*c=100926829804) (hu : (a:ℝ)/10^13 ≤ u)
    (hv : (b:ℝ)/10^13 ≤ v) (hw : (c:ℝ)/10^13 ≤ w) : 0.0100926829804 ≤ u+v+2*w := by
  have t := congrArg (fun i : ℕ => (i:ℝ)) h
  dsimp at t
  push_cast at t
  linarith only [t,hu,hv,hw]

theorem dense_cells : 0.0100926829804 ≤ saving := by
  have a := region_bound (a:=420) (b:=1680) (q:=1680) le_rfl le_rfl (by decide)
  have b := region_bound (a:=700) (b:=1440) (q:=1440) (by decide) (by decide) (by decide)
  have c := region_bound (a:=1440) (b:=1680) (q:=0) (by decide) le_rfl (by decide)
  rw [row12] at a
  rw [row13] at b
  rw [row14] at c
  exact rounded (a:=53934153208) (b:=36336758568) (c:=5327959014) (by decide) a b c





theorem coefficients : 0.0099051411393 ≤ saving := (le_trans (by norm_num) dense_cells)

#print axioms dense_cells
#print axioms coefficients
