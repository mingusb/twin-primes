import LinearParts

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open Strip.Packet MathlibNt.SieveTheory.LiuWeight
open AnalyticNumberTheory.LargeSieve.PanPrincipal

def inBand (X m : ℕ) : Prop :=
  0 < m ∧ (scale X:ℝ)^(1/9:ℝ) ≤ m ∧ (m:ℝ) ≤ (scale X:ℝ)^(1-1/9:ℝ)

def prepared (s : Family) : Prop := ∀ᶠ X : ℕ in atTop, ∀ m ∈ s X, inBand X m

variable {X m d : ℕ} {δ η : ℝ} {s : Family}

theorem available (h : prepared s) (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    ∀ m ∈ s X, C ≤ (X:ℝ)/m := by
  filter_upwards [h,(tendsto_power (by norm_num : 0 < (1:ℝ)/9)).eventually
    (eventually_ge_atTop (C*(4:ℝ)^(1-1/9:ℝ))),eventually_gt_atTop 0] with X a t x
  intro m hm
  obtain ⟨p,_,k⟩ := a m hm
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr p
  have eq : C * (scale X:ℝ)^(1-1/9:ℝ) ≤ X := by
    rw [scale_cast,Real.mul_rpow (by norm_num) (by positivity),←mul_assoc]
    apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (X:ℝ)^(1-1/9:ℝ))).trans
    rw [←Real.rpow_add (by positivity),show (1:ℝ)/9+(1-1/9)=1 by norm_num,Real.rpow_one]
  have y := pm.trans_le k
  exact ((le_div_iff₀ y).mpr eq).trans (div_le_div₀ (by positivity) le_rfl pm k)

theorem absorb_moving {η : ℕ → ℝ} {C : ℝ} (hp : Tendsto (fun X : ℕ => η X * log X) atTop atTop) (cp : 0 < C) : ∀ᶠ X : ℕ in atTop,
    2*(C*scale X/log (scale X:ℝ)^(3:ℝ)) ≤ η X*forecast X := by
  filter_upwards [hp.eventually (eventually_ge_atTop (8*C/(2*c₂))),
    eventually_gt_atTop 1] with X t x
  have pc := positive_c₂
  have h : 1 < (X:ℝ) := by exact_mod_cast x
  have x0 : 0 < (X:ℝ) := by linarith
  have lg := Real.log_pos h
  have v : (X:ℝ) ≤ scale X := by rw [scale_cast]; linarith
  have s := (div_le_iff₀' (by positivity)).mp t
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have w := Real.log_le_log x0 v
  calc
    _ ≤ 2*(C*scale X/log (X:ℝ)^3) :=
      mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) le_rfl (by positivity) (pow_le_pow_left₀ lg.le w _))
        (by norm_num)
    _ ≤ _ := by
      rw [scale_cast,forecast]
      field_simp
      linarith only [s]

theorem centered {η : ℕ → ℝ} (hp : Tendsto (fun X : ℕ => η X * log X) atTop atTop) (hb : prepared s)
    (p : 0 < δ) (q : δ < 1/2) :
    ∀ᶠ X : ℕ in atTop, Packet.normError X s δ ≤ η X*forecast X := by
  obtain ⟨B,C,_,cp,n,h⟩ := balanced_common_profile_primeCentered_natural 3 (1/9) 1
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [level_small B p q,hb,available hb 2,eventually_ge_atTop 2,
    scale_limit.eventually (eventually_ge_atTop n), absorb_moving hp cp] with X lim ok k x nX f
  have pr (m : ℕ) (hm : m ∈ s X) := endpoints x (ok m hm).1 (k m hm)
  have cost (r : ℕ → ℝ) (e : ∀ m ∈ s X, 2 ≤ r m ∧ (m:ℝ)*r m ≤ scale X) :
      (∑ d ∈ Icc 1 (limitQ X δ), wuModulusWeight d * |Packet.drift X s r d|) ≤
        C*scale X / log (scale X:ℝ)^(3:ℝ) :=
    h _ nX _ _ (fun _ => 1) r residue lim
      (fun m hm => (ok m hm).2) (fun _ _ => by norm_num) e
      (fun _ _ => reduced _)
  have up := cost (top X) fun m hm =>
    ⟨(pr m hm).1.trans (pr m hm).2.1,(pr m hm).2.2⟩
  have lo := cost (bot X) fun m hm =>
    ⟨(pr m hm).1,(mul_le_mul_of_nonneg_left (pr m hm).2.1
      (Nat.cast_nonneg m)).trans (pr m hm).2.2⟩
  rw [two_mul] at f
  apply le_trans _ ((add_le_add up lo).trans f)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (wuModulusWeight_nonneg d)

#print axioms available
#print axioms absorb_moving
#print axioms centered
end
end GapTwo.Clump
