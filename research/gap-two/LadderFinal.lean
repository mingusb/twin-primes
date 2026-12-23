import LadderReserve

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

open Strip.Triple (Y yp yl)
variable {X k r D : ℕ}

def station (X : ℕ) := 128*width X

theorem station_lower (X : ℕ) : 2 ≤ station X := by unfold station width; omega

theorem initial :
    ∀ᶠ X : ℕ in atTop, ∀ k r : ℕ, 0 < k → 25*(r+1) ≤ 6*k → reserve X k r 1 := by
  filter_upwards [eventually_gt_atTop 1,Chen.y_ratio.eventually
    (gt_mem_nhds (by norm_num : (1:ℝ)<1.01))] with X x l k r p w
  have u := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have y := yl X
  have t : 0 < (k:ℝ) := Nat.cast_pos.mpr p
  have b : 0 < edge X k := Chen.ep _ _
  have v : (25:ℝ)*((r:ℝ)+1) ≤ 6*k := by exact_mod_cast w
  rw [reserve,Nat.cast_one,one_mul,←log_le_log_iff (by positivity) (by positivity),
    log_pow,edge,Chen.elog,log_rpow (by positivity)]
  push_cast
  rw [one_div,←mul_assoc,←div_eq_mul_inv]
  have g : (2:ℝ)*((r:ℝ)+1)/k ≤ 0.48 := by rw [div_le_iff₀ t];linarith only [v]
  have j := (div_lt_iff₀ u).mp l
  linarith only [u,mul_le_mul g j.le y.le (by norm_num : (0:ℝ) ≤ 0.48)]

theorem terminal_cap (x : 1 < X) (k₀ : station X ≤ k) (a : reserve X k r D)
    (c : edge X (width X)^(Screen.level (width X)+1) ≤ (X:ℝ)^((49:ℝ)/100)) :
    ((D*⌊edge X k⌋₊^(Screen.level (width X)+1):ℕ):ℝ) ≤ (X:ℝ)^((49:ℝ)/100) := by
  have p : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have q := log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have d : (D:ℝ) ≤ (X:ℝ)^(0.485:ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (root_ge X k))).trans a
  have v := (Nat.floor_le (zero_le_one.trans (root_ge X k))).trans
    (anti X (show 0 < station X by have := station_lower X;omega) k₀)
  rw [Nat.cast_mul,Nat.cast_pow]
  refine le_trans (mul_le_mul d (pow_le_pow_left₀ (by positivity) v _) (by positivity)
    (by positivity)) ?_
  have y : 0 < edge X (station X) := Chen.ep _ _
  rw [←power X (width X) (by decide : 0 < 128),←station] at c
  have u := log_le_log (pow_pos (pow_pos y 128) _) c
  rw [log_pow,log_pow,log_rpow p] at u
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow p,log_pow,log_rpow p]
  push_cast at u ⊢
  linarith only [u,q]

#print axioms initial
#print axioms terminal_cap
end
end GapTwo.Ladder
