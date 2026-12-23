import PublishedGap
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Totient

/-! Localize the two limiting estimates in the progression normalization.
We keep the external preprint's bounds explicit. In particular the
choice of a test function, the pre-sieving cutoff and the quantifiers
in the finite statement are proved, not postulated. -/
namespace PrimeWindows.Gap.Localize
open Progression Published Finset Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1600000

structure Test where
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  nonneg : ∀ u, 0 ≤ g u
  normalized : (∫ u, g u) = 1
  inside : tsupport g ⊆ Set.Ioo 1 2

theorem bump {m : ℕ} (pos : 0 < m) :
    ∃ φ : Test, ∀ u, φ.g u ≠ 0 → 1 < u ∧ (m:ℝ)*(u-1) < 1 := by
  let a : ℝ := (4 * m)⁻¹
  have mp : (0:ℝ) < m := by exact_mod_cast pos
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast pos
  have ap : 0 < a := by unfold a; positivity
  have eq : (m:ℝ)*a = 1/4 := by unfold a; field_simp
  have alo : a ≤ 1/4 := by nlinarith only [mul_le_mul_of_nonneg_right m1 ap.le,eq]
  let F : ContDiffBump (1+2*a) := ⟨a/2, a, by positivity, by linarith⟩
  have enclosed (u : ℝ) (hu : u ∈ tsupport (F.normed volume)) :
      1 < u ∧ u < 2 ∧ (m:ℝ)*(u-1) < 1 := by
    rw [F.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
    change -a ≤ u - (1+2*a) ∧ u - (1+2*a) ≤ a at hu
    have w : u-1 ≤ 3*a := by linarith only [hu.2]
    exact ⟨by linarith,by linarith,by linarith only [mul_le_mul_of_nonneg_left w mp.le,eq]⟩
  refine ⟨⟨F.normed volume,F.contDiff_normed,F.hasCompactSupport_normed,
    F.nonneg_normed,F.integral_normed,?_⟩,?_⟩
  · intro u hu
    exact ⟨(enclosed u hu).1,(enclosed u hu).2.1⟩
  · intro u hu
    have h := enclosed u (subset_tsupport _ hu)
    exact ⟨h.1,h.2.2⟩

def cutoff (x : ℕ) := ⌊Real.log (Real.log (Real.log x))⌋₊

theorem grows : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

def band (x : ℕ) (c : ℕ → ℕ) :=
  (Ioc x (2*x)).filter fun n => n ≡ c (cutoff x) [MOD wheel (cutoff x)]

def normalize (φ : Test) (x n : ℕ) : ℝ :=
  let W := wheel (cutoff x)
  let B := ((Nat.totient W:ℝ) * Real.log x) / W
  (W:ℝ) * B^34 / x * φ.g ((n:ℝ)/x)

theorem nonnegative (φ : Test) (x n : ℕ) : 0 ≤ normalize φ x n := by
  unfold normalize
  exact mul_nonneg (by positivity) (φ.nonneg _)

def primeSum (H : Finset ℕ) (φ : Test) (c : ℕ → ℕ) (T : ℕ → ℕ → ℝ) (x : ℕ) :=
  ∑ n ∈ band x c, normalize φ x n * T x n * (hits H n).card

def total (φ : Test) (c : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (x : ℕ) :=
  ∑ n ∈ band x c, normalize φ x n * w x n

/-- Lemmas 3.1098, 3.1100, 3.1106 and 3.1107, in their
one-sided limit formulation. The weights can depend on the progression.
There is no quantifier over interval lengths or requested gain. -/
def Source : Prop :=
  ∀ H : Finset ℕ, H.card = 34 → Admissible H → ∀ φ : Test,
    ∀ c : ℕ → ℕ, (∀ᶠ t in atTop, eligible H t (c t)) →
      ∃ w T : ℕ → ℕ → ℝ,
        (∀ᶠ x in atTop, ∀ n ∈ band x c, 0 ≤ w x n ∧ T x n ≤ w x n) ∧
        (∀ l : ℝ, l < 0.9553671275858655 → ∀ᶠ x in atTop, l < primeSum H φ c T x) ∧
        (∀ u : ℝ, 0.95536081653125 < u → ∀ᶠ x in atTop, total φ c w x < u)

theorem localize (s : Source) : printed := by
  intro H size adm m pos y c ok ε ep
  obtain ⟨φ,hφ⟩ := bump pos
  obtain ⟨w,T,compare,lo,hi⟩ := s H size adm φ c (eventually_atTop.2 ⟨y,ok⟩)
  have a := lo (0.9553671275858655-ε) (by linarith)
  have b := hi (0.95536081653125+ε) (by linarith)
  apply eventually_atTop.1
  filter_upwards [compare,a,b,grows.eventually (eventually_ge_atTop y),eventually_gt_atTop 0]
    with x hx hl hu hy xp
  let u := (band x c).filter fun n : ℕ => φ.g ((n:ℝ)/x) ≠ 0
  let f := fun n => normalize φ x n * w x n
  let g := fun n => normalize φ x n * T x n
  have keep (n : ℕ) (hn : n ∈ u) :
      interval m x n ∧ n ≡ c (cutoff x) [MOD wheel (cutoff x)] := by
    obtain ⟨z, nz⟩ := mem_filter.mp hn
    obtain ⟨jn,con⟩ := mem_filter.mp z
    have xlt := (mem_Ioc.mp jn).1
    refine ⟨⟨xlt,?_⟩,con⟩
    have v := (hφ _ nz).2
    have xr : (0:ℝ) < x := by exact_mod_cast xp
    rw [div_sub_one xr.ne',← mul_div_assoc,div_lt_iff₀ xr,one_mul] at v
    exact_mod_cast (show (m:ℝ)*↑(n-x) < x by rw [Nat.cast_sub xlt.le]; exact v)
  have positive (n : ℕ) (hn : n ∈ u) : 0 ≤ f n :=
    mul_nonneg (nonnegative _ _ _) (hx _ (mem_filter.mp hn).1).1
  have dominates (n : ℕ) (hn : n ∈ u) : g n ≤ f n :=
    mul_le_mul_of_nonneg_left (hx _ (mem_filter.mp hn).1).2 (nonnegative _ _ _)
  refine ⟨_,hy,⟨u,f,g,keep,positive,dominates⟩,?_,?_⟩
  · change _ ≤ ∑ n ∈ u, g n * (hits H n).card
    refine hl.le.trans_eq ?_
    unfold primeSum u g
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    split
    · rfl
    · rename_i h
      simp [normalize,not_not.mp h]
  · change ∑ n ∈ u, f n ≤ _
    refine le_trans (le_of_eq ?_) hu.le
    unfold total u f
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    split
    · rfl
    · rename_i h
      simp [normalize,not_not.mp h]

theorem count (s : Source) : 5555 ≤ Extract.Tally Extract.After 0 1000000 :=
  (consequences (localize s)).2.1

#print axioms bump
#print axioms grows
#print axioms localize
#print axioms count
end
end PrimeWindows.Gap.Localize
