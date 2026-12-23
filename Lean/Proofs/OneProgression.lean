module
public import DifferenceRows

@[expose] public section


/-! The 34-mark after-gap comparisons use one prescribed sequence of
residue classes per pattern. They do not require the localization
estimates for the quantitative logarithmic-spacing claim. See Song
and Yue, 2612.03065v1, Definitions 3.1092–3, 3.1097 and Lemma 3.1115. -/
namespace PrimeWindows.Gap.OneProgression
open Real Filter Finset Extract Progression Classical
noncomputable section
set_option maxHeartbeats 950000

def level (x : ℕ) := ⌊log (log (log (x:ℝ)))⌋₊
theorem rises : Tendsto level atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

def cap (H : Finset ℕ) := H.sup id
def ready (H : Finset ℕ) := tagPrime (cap H) (cap H)
def goodClass (H : Finset ℕ) (t c : ℕ) :=
  eligible H t c ∧ (ready H ≤ t → ∀ n, n ≡ c [MOD wheel t] → Filled H (cap H) n)
theorem available {H : Finset ℕ} (adm : Admissible H) (t : ℕ) :
    ∃ c, goodClass H t c := by
  have fits : ∀ h ∈ H, h ≤ cap H := fun _ m => le_sup (f:=id) m
  by_cases h : ready H ≤ t
  · obtain ⟨c,u,w⟩ := simultaneous_tags adm fits t h
    exact ⟨c,u,fun _ => w⟩
  choose b ok _ using pick_tags adm fits
  have pr : ∀ q ∈ Nat.primesLE t, q.Prime := fun _ m => (Nat.mem_primesLE.mp m).2
  obtain ⟨z,a,d⟩ := simultaneous b _ pr
  refine ⟨z,⟨a,?_⟩,fun f => (h f).elim⟩
  intro i mi
  apply Nat.coprime_prod_right_iff.mpr
  intro q mq
  apply Nat.Coprime.symm
  apply (pr q mq).coprime_iff_not_dvd.mpr
  intro dv
  exact ok q (pr q mq) i mi (Nat.modEq_zero_iff_dvd.mp
    (((d q mq).add_right i).symm.trans dv.modEq_zero_nat))

def chosen {H : Finset ℕ} (adm : Admissible H) (t : ℕ) := Nat.find (available adm t)
theorem valid {H : Finset ℕ} (adm : Admissible H) (t : ℕ) :
    goodClass H t (chosen adm t) := Nat.find_spec (available adm t)

def site {H : Finset ℕ} (adm : Admissible H) (x : ℕ) :=
  (Ioo x (2*x)).filter fun n => n ≡ chosen adm (level x) [MOD wheel (level x)]
def score {H : Finset ℕ} (adm : Admissible H) (w : ℕ → ℕ → ℝ) (x : ℕ) :=
  (∑ n ∈ site adm x, w x n * (hits H n).card) / (∑ n ∈ site adm x, w x n)
def OneMean (k : ℕ) :=
  ∀ H : Finset ℕ, H.card = k → ∀ adm : Admissible H,
    ∃ w : ℕ → ℕ → ℝ, (∀ x n, n ∈ site adm x → 0 ≤ w x n) ∧
    1 < liminf (score adm w) atTop

theorem two {H : Finset ℕ} {adm : Admissible H} {w : ℕ → ℕ → ℝ}
    (pos : ∀ x n, n ∈ site adm x → 0 ≤ w x n)
    (win : 1 < liminf (score adm w) atTop) :
    ∀ᶠ x : ℕ in atTop, ∃ n ∈ site adm x, 1 < (hits H n).card := by
  have low : IsBoundedUnder (· ≥ ·) atTop (score adm w) := by
    refine ⟨0,eventually_map.mpr (Eventually.of_forall fun x => ?_)⟩
    apply div_nonneg
    · exact sum_nonneg (fun n m => mul_nonneg (pos x n m) (by positivity))
    · exact sum_nonneg (pos x)
  filter_upwards [eventually_lt_of_lt_liminf win low] with x h
  by_contra! few
  have e : ∑ n ∈ site adm x, w x n * (hits H n).card ≤ ∑ n ∈ site adm x, w x n := by
    apply sum_le_sum
    intro n hn
    have sm : ((hits H n).card:ℝ) ≤ 1 := by exact_mod_cast few n hn
    exact mul_le_of_le_one_right (pos x n hn) sm
  have d := sum_nonneg (s:=site adm x) (pos x)
  unfold score at h
  rcases d.eq_or_lt with a|a
  · norm_num [← a] at h
  · exact h.not_ge ((div_le_iff₀ a).mpr (by rwa [one_mul]))

theorem capture {k : ℕ} (src : OneMean k) : Counts.MeetsAll k After := by
  intro H card adm
  obtain ⟨M,hM⟩ := deadline (range (H.sup id + 1))
  let S := H.image (fun x => 1*x+M)
  have size : S.card = k := by
    rw [show S = H.image (fun x => x+M) by simp [S]]
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),card]
  have ad : Admissible S := affine (fun p hp => Or.inr (adm p hp))
  have lo : ∀ i ∈ S, M ≤ i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    omega
  obtain ⟨w,pos,win⟩ := src S size ad
  obtain ⟨x,⟨n,mn,many⟩,ht,hs⟩ := ((two pos win).and
    ((rises.eventually (eventually_ge_atTop (ready S))).and
      (eventually_ge_atTop (ready S+2)))).exists
  obtain ⟨mx,hp⟩ := mem_filter.mp mn
  have bound := (mem_Ioo.mp mx).1
  have f := (valid ad _).2 ht n hp
  have tag : tagPrime (cap S) (cap S) < n := by change ready S < n; omega
  have up : ∀ i ∈ S, i ≤ cap S := fun _ v => le_sup (f:=id) v
  obtain ⟨i,mi,l,ml,lt,a,u,v,z⟩ := first_gap lo up f tag (by omega) many
  obtain ⟨b,hb,rfl⟩ := mem_image.mp mi
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ml
  have by' : d ≤ H.sup id := le_sup (f := id) hd
  have after := hM _ _ _ u v z (mem_range.mpr (by omega))
  exact ⟨b,hb,d,hd,by omega,by convert after using 1; omega⟩

theorem rows (src : OneMean 34) : Differences.Rows After := Differences.all (capture src)
/-- The lower limit in 3.1115 is more than sufficient. The original
weight may vanish on some sites. No lower bound on its density or
uniformity in the pattern or the smooth profile is used. -/
def reported :=
  ∀ H : Finset ℕ, H.card = 34 → ∀ adm : Admissible H,
    ∃ w : ℕ → ℕ → ℝ, (∀ x n, n ∈ site adm x → 0 ≤ w x n) ∧
    1.000006605 < liminf (score adm w) atTop

theorem corollary (source : reported) : Differences.Rows After := by
  apply rows
  intro H h adm
  obtain ⟨w,pos,win⟩ := source H h adm
  exact ⟨w,pos,lt_trans (by norm_num) win⟩
#print axioms corollary
#print axioms rows
end
end PrimeWindows.Gap.OneProgression
