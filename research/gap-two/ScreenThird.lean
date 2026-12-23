import ScreenProbeError

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Triple (Y yp yl)

def span (X : ℕ) := 4 * width X
def root (X : ℕ) := edge X (span X)
def corn (X : ℕ) := panel X (span X)
def sift (X : ℕ) := rough X (span X)
def bound (X : ℕ) := ⌊edge X 3⌋₊

theorem span_ok (X : ℕ) : (2*((0:ℕ):ℝ)+8)*Drift.scale X ≤ width X := by
  rw [width];push_cast
  linarith only [depth_ok X]

theorem root_law (X : ℕ) : root X ^ 4 = edge X (width X) := by
  have u := Chen.yp0 X
  have w : 0 < (width X:ℝ) := by unfold width; positivity
  rw [root,edge,edge,Chen.edge,Chen.edge,←Real.rpow_mul_natCast u.le]
  congr 1
  rw [span]; push_cast
  field_simp

theorem root_top : Tendsto root atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [edge_growth.eventually (eventually_ge_atTop (b^4))] with X x
  rw [←root_law] at x
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (show 0 ≤ root X from (Chen.ep _ _).le) x

theorem root_one (X : ℕ) : 1 ≤ root X := Real.one_le_rpow (yp X).le (by positivity)

theorem cube (X : ℕ) : edge X 3 ^ 3 = (Y X:ℝ) := by
  rw [edge,Chen.edge,←Real.rpow_mul_natCast (Chen.yp0 X).le]
  norm_num

theorem cap : ∀ᶠ X : ℕ in atTop,
    ((bound X * ⌊root X⌋₊ ^ (level (width X)+1):ℕ):ℝ) ≤ (X:ℝ)^((49:ℝ)/100) := by
  filter_upwards [cut 0,eventually_gt_atTop 1,Chen.y_ratio.eventually
    (gt_mem_nhds (by norm_num : (1:ℝ)<1.01))] with X d x r
  have u := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ) < X)
  have t := (div_lt_iff₀ u).mp r
  have p : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have y := Chen.yp0 X
  have a : 0 < root X := zero_lt_one.trans_le (root_one X)
  have b : 0 < edge X 3 := Chen.ep _ _
  have c := (d _ (span_ok X)).2
  rw [←root_law,←pow_mul,mul_comm, show ∀ n : ℕ, root X ^ (n*4) = (root X ^ n)^4 from
    fun n => pow_mul _ _ _] at c
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul (Nat.floor_le b.le) (pow_le_pow_left₀ (by positivity) (Nat.floor_le a.le) _)
    (by positivity) b.le).trans ?_
  rw [←log_le_log_iff (by positivity) (by positivity), log_mul b.ne' (by positivity),
    log_rpow p,edge,Chen.elog]
  have v := log_le_log (by positivity) c
  rw [log_pow,log_rpow p] at v
  push_cast at v ⊢
  linarith only [v,t,u]

#print axioms root_law
#print axioms root_top
#print axioms cube
#print axioms cap
end
end GapTwo.Screen
