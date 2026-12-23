module
public import Strip.Theorem

@[expose] public section


/-! Distribution of m*r, where r is prime and m lies in an arbitrary
set of integers. A member of the set need not itself be prime. -/
namespace Strip.Packet
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue
open scoped Topology
noncomputable section

abbrev Family := ℕ → Finset ℕ

def fits (X m : ℕ) : Prop :=
  0 < m ∧ (scale X:ℝ)^(1/4:ℝ) ≤ m ∧ (m:ℝ) ≤ (scale X:ℝ)^(1-1/4:ℝ)

def ready (s : Family) : Prop := ∀ᶠ X : ℕ in atTop, ∀ m ∈ s X, fits X m

def clean (s : Family) (δ : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ m ∈ s X, ∀ d, d ∣ moduli X δ → m.Coprime d

variable {X m d : ℕ} {δ η : ℝ} {s : Family}

theorem min_size (h : ready s) (C : ℝ) : ∀ᶠ X : ℕ in atTop,
    ∀ m ∈ s X, C ≤ (X:ℝ)/m := by
  filter_upwards [h,(tendsto_power (by norm_num : 0 < (1:ℝ)/4)).eventually
    (eventually_ge_atTop (C*(4:ℝ)^(1-1/4:ℝ))),eventually_gt_atTop 0] with X a t x
  intro m hm
  obtain ⟨p,_,k⟩ := a m hm
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr p
  have eq : C * (scale X:ℝ)^(1-1/4:ℝ) ≤ X := by
    rw [scale_cast,Real.mul_rpow (by norm_num) (by positivity),←mul_assoc]
    apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (X:ℝ)^(1-1/4:ℝ))).trans
    rw [←Real.rpow_add (by positivity),show (1:ℝ)/4+(1-1/4)=1 by norm_num,Real.rpow_one]
  have y := pm.trans_le k
  exact ((le_div_iff₀ y).mpr eq).trans (div_le_div₀ (by positivity) le_rfl pm k)

def products (X : ℕ) (s : Family) := ∑ m ∈ s X, ((slice X m).card:ℝ)
def total (X : ℕ) (s : Family) := ∑ m ∈ s X, weight X m

theorem products_nn (X : ℕ) (s : Family) : 0 ≤ products X s :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem products_upper (hp : 0 < η) (hb : ready s) :
    ∀ᶠ X : ℕ in atTop, products X s ≤ (1+5*η)*((X:ℝ)/log X)*total X s := by
  obtain ⟨C,h⟩ := eventually_atTop.mp (relative_error hp)
  filter_upwards [hb,min_size hb C,min_size hb 2,eventually_ge_atTop 2] with X w n e hx
  unfold products total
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

def drift (X : ℕ) (s : Family) (f : ℕ → ℝ) (d : ℕ) :=
  primeCenteredAPSum (s X) (fun _ => 1) f d (residue d)

def residual (X : ℕ) (s : Family) (d : ℕ) :=
  drift X s (top X) d - drift X s (bot X) d

def count (X : ℕ) (s : Family) (d : ℕ) :=
  ∑ m ∈ s X, ∑ r ∈ slice X m, if d ∣ m*r-2 then (1:ℝ) else 0

theorem expansion (hd : d ∣ moduli X δ)
    (good : ∀ m ∈ s X, fits X m)
    (small : ∀ m ∈ s X, ∀ t, t ∣ moduli X δ → m.Coprime t)
    (hl : ∀ m ∈ s X, bot X m ≤ top X m) :
    count X s d = products X s / d.totient + residual X s d := by
  have r : residue d = 2 := if_pos (two_coprime hd)
  unfold count products residual drift primeCenteredAPSum
  rw [r,sum_div,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have mp := (good m hm).1
  have cp := small m hm d hd
  rw [count_difference mp (hl _ hm),slice_card (hl _ hm),if_pos cp,if_pos cp]
  ring

def normError (X : ℕ) (s : Family) (δ : ℝ) :=
  ∑ d ∈ Icc 1 (limitQ X δ), wuModulusWeight d * |residual X s d|

theorem distribution {η : ℝ} (hp : 0 < η) (hb : ready s)
    (p : 0 < δ) (q : δ < 1/2) :
    ∀ᶠ X : ℕ in atTop, normError X s δ ≤ η*forecast X := by
  obtain ⟨B,C,_,cp,n,h⟩ := balanced_common_profile_primeCentered_natural 3 (1/4) 1
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [level_small B p q,hb,min_size hb 2,eventually_ge_atTop 2,
    scale_limit.eventually (eventually_ge_atTop n), absorb hp cp] with X lim ok k x nX f
  have pr (m : ℕ) (hm : m ∈ s X) := endpoints x (ok m hm).1 (k m hm)
  have cost (r : ℕ → ℝ) (e : ∀ m ∈ s X, 2 ≤ r m ∧ (m:ℝ)*r m ≤ scale X) :
      (∑ d ∈ Icc 1 (limitQ X δ), wuModulusWeight d * |drift X s r d|) ≤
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

#print axioms distribution
end
end Strip.Packet
