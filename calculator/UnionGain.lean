import UnionTicks
import UnionIntegrals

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

theorem twelve (x y : ℝ) :
    (x,y) ∈ region 420 1680 1680 ↔ 1/12<x ∧ x<1/3 ∧ 1/3<y ∧ x<y ∧ y<1-x-y := by
  norm_num [region,N]; constructor <;> rintro ⟨a,b,c,d,e⟩ <;>
    exact ⟨by linarith,by linarith,by linarith,d,by linarith⟩

theorem thirteen (x y : ℝ) :
    (x,y) ∈ region 700 1440 1440 ↔ 5/36<x ∧ x<2/7 ∧ 2/7<y ∧ x<y ∧ y<1-x-y := by
  norm_num [region,N]; constructor <;> rintro ⟨a,b,c,d,e⟩ <;>
    exact ⟨by linarith,by linarith,by linarith,d,by linarith⟩

theorem fourteen (x y : ℝ) :
    (x,y) ∈ region 1440 1680 0 ↔ 2/7<x ∧ x<1/3 ∧ x<y ∧ y<1-x-y := by
  norm_num [region,N]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨by linarith,by linarith,d,by linarith⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨by linarith,by linarith,by linarith,c,by linarith⟩

/-- These are the two deductions before taking their maximum. In a
pointwise comparison the baseline may be any coefficient ≥3.2506868. -/
theorem options (x y K : ℝ) (h : 3.2506868 ≤ K) :
    credit x y ≤ max (K-2/(low x y/5)) (psi (hplus x y)) := by
  unfold credit
  rw [show 2/(low x y/5) = 10/low x y by ring]
  exact max_le_max (sub_le_sub h le_rfl) le_rfl

theorem coefficients : 0.0099051411393 ≤ saving := (le_trans (by norm_num) dense_cells)

#print axioms dense_cells
#print axioms coefficients
