module
public import SharpMass
public import Three

@[expose] public section


/-! The interval product estimate in Strip.Packet, with the balanced
range widened from [1/4,3/4] to [1/5,4/5]. No coprimality condition
is needed for the centered discrepancy. -/
namespace GapTwo.Switch
open Strip Strip.Packet MathlibNt.SieveTheory.LiuWeight
open AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue
open scoped Topology
noncomputable section

def inBand (X m : ℕ) : Prop :=
  0 < m ∧ (scale X:ℝ)^(1/5:ℝ) ≤ m ∧ (m:ℝ) ≤ (scale X:ℝ)^(1-1/5:ℝ)

def prepared (s : Family) : Prop := ∀ᶠ X : ℕ in atTop, ∀ m ∈ s X, inBand X m

variable {X m d : ℕ} {δ η : ℝ} {s : Family}

theorem available (h : prepared s) (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    ∀ m ∈ s X, C ≤ (X:ℝ)/m := by
  filter_upwards [h,(tendsto_power (by norm_num : 0 < (1:ℝ)/5)).eventually
    (eventually_ge_atTop (C*(4:ℝ)^(1-1/5:ℝ))),eventually_gt_atTop 0] with X a t x
  intro m hm
  obtain ⟨p,_,k⟩ := a m hm
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr p
  have eq : C * (scale X:ℝ)^(1-1/5:ℝ) ≤ X := by
    rw [scale_cast,Real.mul_rpow (by norm_num) (by positivity),←mul_assoc]
    apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (X:ℝ)^(1-1/5:ℝ))).trans
    rw [←Real.rpow_add (by positivity),show (1:ℝ)/5+(1-1/5)=1 by norm_num,Real.rpow_one]
  have y := pm.trans_le k
  exact ((le_div_iff₀ y).mpr eq).trans (div_le_div₀ (by positivity) le_rfl pm k)

theorem prime_volume (hp : 0 < η) (hb : prepared s) :
    ∀ᶠ X : ℕ in atTop, Packet.products X s ≤ (1+5*η)*((X:ℝ)/log X)*Packet.total X s := by
  obtain ⟨C,h⟩ := eventually_atTop.mp (relative_error hp)
  filter_upwards [hb,available hb C,available hb 2,eventually_ge_atTop 2] with X w n e hx
  unfold Packet.products Packet.total
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have p := (w m hm).1
  have pm : (0:ℝ) < m := by exact_mod_cast p
  have px : (2:ℝ) ≤ X := by exact_mod_cast hx
  obtain ⟨_,lu,_⟩ := endpoints hx p (e m hm)
  have lb : (X:ℝ)/m ≤ bot X m :=
    div_le_div_of_nonneg_right (by linarith) pm.le
  have ge := (n m hm).trans lb
  have d : top X m - bot X m = (X:ℝ)/m := by unfold top bot;ring
  have s : bot X m + top X m ≤ 5*((X:ℝ)/m) := by
    unfold top bot
    rw [←add_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) pm.le
  have w := difference hp (e m hm) lb lu d s (h _ ge) (h _ (ge.trans lu))
  rw [slice_card lu,mul_assoc,←weight_identity (by omega) p]
  exact w

theorem centered {η : ℝ} (hp : 0 < η) (hb : prepared s)
    (p : 0 < δ) (q : δ < 1/2) :
    ∀ᶠ X : ℕ in atTop, Packet.normError X s δ ≤ η*forecast X := by
  obtain ⟨B,C,_,cp,n,h⟩ := balanced_common_profile_primeCentered_natural 3 (1/5) 1
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [level_small B p q,hb,available hb 2,eventually_ge_atTop 2,
    scale_limit.eventually (eventually_ge_atTop n), absorb hp cp] with X lim ok k x nX f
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


#print axioms centered
#print axioms prime_volume
end
end GapTwo.Switch
