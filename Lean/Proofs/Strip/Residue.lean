module
public import Strip.Primes

@[expose] public section


/-! Error on the residue 2 on odd moduli. Even moduli are never charged,
but the distribution theorem needs a reduced class on all moduli. -/
namespace Strip
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue
open scoped Topology
noncomputable section

def residue (d : ℕ) := if Nat.Coprime 2 d then 2 else 1
def drift (X : ℕ) (b : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  primeCenteredAPSum (factors X b) (fun _ => 1) f d (residue d)

def residual (X : ℕ) (b : ℝ) (d : ℕ) :=
  drift X b (top X) d - drift X b (bot X) d

def count (X : ℕ) (b : ℝ) (d : ℕ) :=
  ∑ m ∈ factors X b, ∑ r ∈ slice X m, if d ∣ m*r-2 then (1:ℝ) else 0

theorem reduced (d : ℕ) : (residue d).Coprime d := by
  unfold residue
  split
  · assumption
  · exact Nat.coprime_one_left _

variable {X m d : ℕ} {b δ : ℝ}

theorem prefix_count (m d : ℕ) (mp : 0 < m) (t : ℝ) :
    (scaledPrimeCount (m*t) d 2 m : ℝ) =
      ∑ r ∈ range (⌊t⌋₊+1), if r.Prime ∧ m*r ≡ 2 [MOD d] then (1:ℝ) else 0 := by
  have e : (m:ℝ)*t/m = t := by
    have pm : (0:ℝ) < m := by exact_mod_cast mp
    field_simp
  rw [scaledPrimeCount,scaledPrimeSet,e,sum_boole]

theorem count_difference (mp : 0 < m) (hl : bot X m ≤ top X m) :
    (∑ r ∈ slice X m, if d ∣ m*r-2 then (1:ℝ) else 0) =
    (scaledPrimeCount (m*top X m) d 2 m:ℝ) - scaledPrimeCount (m*bot X m) d 2 m := by
  rw [prefix_count _ _ mp,prefix_count _ _ mp,←prefix_diff _ (Nat.floor_mono hl)]
  unfold slice
  rw [sum_filter]
  apply sum_congr rfl
  intro r hr
  by_cases q : r.Prime
  · have ok : m*r ≡ 2 [MOD d] ↔ d ∣ m*r-2 := by
      have two : 2 ≤ m*r := q.two_le.trans (Nat.le_mul_of_pos_left _ mp)
      rw [←Nat.modEq_iff_dvd' two]
      exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
    simp [q,ok]
  · simp [q]

theorem expansion (hd : d ∣ moduli X δ)
    (small : ∀ m ∈ factors X b, radius X δ < m)
    (hl : ∀ m ∈ factors X b, bot X m ≤ top X m) :
    count X b d = products X b / d.totient + residual X b d := by
  have r : residue d = 2 := if_pos (two_coprime hd)
  unfold count products residual drift primeCenteredAPSum
  rw [r,sum_div,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have mp := (factor_iff.mp hm).2.2
  have cp := no_small_factor mp (small _ hm) hd
  rw [count_difference mp.pos (hl _ hm),slice_card (hl _ hm),if_pos cp,if_pos cp]
  ring

def normError (X : ℕ) (b : ℝ) (δ : ℝ) :=
  ∑ d ∈ Icc 1 (limitQ X δ), wuModulusWeight d * |residual X b d|

#print axioms expansion
theorem absorb {η C : ℝ} (hp : 0 < η) (cp : 0 < C) : ∀ᶠ X : ℕ in atTop,
    2*(C*scale X/log (scale X:ℝ)^(3:ℝ)) ≤ η*forecast X := by
  have l : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [l.eventually (eventually_ge_atTop (8*C/(η*2*c₂))),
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

theorem distribution {η : ℝ} (hp : 0 < η) (hb : b < 3/5)
    (p : 0 < δ) (q : δ < 1/2) :
    ∀ᶠ X : ℕ in atTop, normError X b δ ≤ η*forecast X := by
  obtain ⟨B,C,_,cp,n,h⟩ := balanced_common_profile_primeCentered_natural 3 (1/4) 1
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [level_small B p q,halfslot,min_size hb 2,eventually_ge_atTop 2,
    scale_limit.eventually (eventually_ge_atTop n), absorb hp cp] with X lim slot k x nX f
  have pr (m : ℕ) (hm : m ∈ factors X b) := endpoints x (factor_iff.mp hm).2.2.pos (k m hm)
  have cost (r : ℕ → ℝ) (e : ∀ m ∈ factors X b, 2 ≤ r m ∧ (m:ℝ)*r m ≤ scale X) :
      (∑ d ∈ Icc 1 (limitQ X δ), wuModulusWeight d * |drift X b r d|) ≤
        C*scale X / log (scale X:ℝ)^(3:ℝ) :=
    h _ nX _ _ (fun _ => 1) r residue lim
      (fun _ hm => filtered_factor x slot hb hm) (fun _ _ => by norm_num) e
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
end Strip
