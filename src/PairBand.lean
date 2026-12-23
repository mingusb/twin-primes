import TwinCap
import QuarterAux

/-! A further use of Ibarra's twofold correction (Lemma 5.1) on the
additional positive pair range of Section 10.1. This file checks the
support, the numerical hypotheses of the lemma, and the integrated
minorant. The analytic sieve lemma is cited separately. -/
namespace PrimeWindows.PairBand
noncomputable section

def R (t : ℝ) := min ((1-t)/2) (1-5*t/2)
def D (t : ℝ) := t + R t
def T (t : ℝ) := t ∈ Set.Icc (0.24589:ℝ) 0.264
def U (u : ℝ) := u ∈ Set.Icc (0.12313:ℝ) 0.163

theorem span {t : ℝ} (h : T t) : 0.34 ≤ R t ∧ R t ≤ 0.377055 := by
  unfold R
  obtain ⟨a,b⟩ := h
  exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩

theorem supports {t u : ℝ} (ht : T t) (hu : U u) :
    u < t ∧ 2*t < D t ∧ t+2*u < D t ∧ 2 < R t/0.12313 ∧ R t/0.12313 < 4 ∧
    1 < (R t-u)/0.12313 ∧ (R t-u)/0.12313 < 2.3 ∧
    2 ≤ (1-t-u)/(R t-u) := by
  obtain ⟨l,h⟩ := span ht
  obtain ⟨a,b⟩ := ht
  obtain ⟨c,d⟩ := hu
  have e : R t ≤ (1-t)/2 := min_le_left _ _
  have p : 0 < R t-u := by linarith
  unfold D
  have j : (0:ℝ) < 0.12313 := by norm_num
  exact ⟨by linarith,by linarith,by linarith,(lt_div_iff₀ j).mpr (by linarith),
    (div_lt_iff₀ j).mpr (by linarith),(lt_div_iff₀ j).mpr (by linarith),
    (div_lt_iff₀ j).mpr (by linarith),(le_div_iff₀ p).mpr (by linarith)⟩

/-- The upper argument is lowered to 2.3 by moving the cutoff down.
All added factors still pass the square test at the original level. -/
theorem added {t u y : ℝ} (ht : T t) (hu : U u) (hy : y ≤ (R t-u)/2.3) :
    y < 0.12313 ∧ y < u ∧ t+u+2*y < D t := by
  obtain ⟨l,h⟩ := span ht
  obtain ⟨a,b⟩ := hu
  have q := (le_div_iff₀ (by norm_num : (0:ℝ) < 2.3)).mp hy
  unfold D
  exact ⟨by linarith,by linarith,by linarith⟩

theorem row_conditions :
    (2:ℝ) < 2.3 ∧ (2.3:ℝ) < 3 ∧ (4:ℝ)/2.3 ≤ 2 ∧ (3:ℝ) ≤ 3.938 ∧
    (3.938:ℝ) ≤ 5 ∧ (2:ℝ) ≤ 3.938*(1-1/2.3) := by norm_num

theorem denominator {t u : ℝ} (ht : T t) (hu : U u) :
    0 < t*u*(R t-u) ∧ t*u*(R t-u) ≤ 0.008639 := by
  have l := (span ht).1
  have p : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have k : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have d := hu.2
  have b : u*(R t-u) ≤ 0.163*(R t-0.163) := by
    linarith only [mul_nonneg (sub_nonneg.mpr d)
      (show 0 ≤ R t - 0.163 - u by linarith only [d,l])]
  have a : t*(R t-0.163) ≤ 0.053 := by
    by_cases z : t ≤ 0.25
    · have m : R t ≤ (1-t)/2 := min_le_left _ _
      linarith only [mul_le_mul_of_nonneg_left m p.le,sq_nonneg (t-0.25),z]
    · have m : R t ≤ 1-5*t/2 := min_le_right _ _
      linarith only [mul_le_mul_of_nonneg_left m p.le,sq_nonneg (t-0.25),z]
  exact ⟨mul_pos (mul_pos p k) (by linarith),
    by linarith only [mul_le_mul_of_nonneg_left b p.le,a]⟩

def unitSaving : ℝ := 0.0175/0.008639

theorem minorant {t u : ℝ} (ht : T t) (hu : U u) :
    unitSaving ≤ 0.0175/(t*u*(R t-u)) :=
  div_le_div_of_nonneg_left (by norm_num) (denominator ht hu).1 (denominator ht hu).2

def extra : ℝ :=
  ∫ _t in (0.24589:ℝ)..0.264, ∫ _u in (0.12313:ℝ)..0.163, unitSaving

theorem rectangle : 0.00146264611 < extra := by
  norm_num [extra,unitSaving,intervalIntegral.integral_const,smul_eq_mul]

#print axioms supports
#print axioms added
#print axioms minorant
#print axioms rectangle
end
end PrimeWindows.PairBand
