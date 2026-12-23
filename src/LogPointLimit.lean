import PointLimit
import FactorMean

/-! The log score here is averaged over the loose fifth-root pool.
The earlier fourth-root average has a different denominator. -/
namespace ShiftTest
open Classical Filter Topology Finset Real
noncomputable section

def looseMean (X : ℕ) : ℝ :=
  (∑ p ∈ looseRows X, exponent (p+2)) / (looseRows X).card

theorem least_exponent_nonneg (p : ℕ) : 0 ≤ exponent (p+2) :=
  div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

theorem least_exponent_le_one (p : ℕ) : exponent (p+2) ≤ 1 := by
  by_cases h : (p+2).Prime
  · exact (prime_value h).le
  linarith only [composite_value (by omega : 1 < p+2) h]

theorem cutoff_exponent {n : ℕ} (h : 1 < n) :
    closeFactors n ↔ 0.495 ≤ exponent n := by
  have a : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have q : 0 < (n.minFac:ℝ) := by exact_mod_cast Nat.minFac_pos n
  have v : 0 < log n := log_pos (by exact_mod_cast h)
  have cmp : closeFactors n ↔ (n:ℝ)^99 ≤ (n.minFac:ℝ)^200 := by
    unfold closeFactors
    exact_mod_cast Iff.rfl
  rw [cmp,← Real.log_le_log_iff (by positivity) (by positivity),
    log_pow,log_pow,exponent,le_div_iff₀ v]
  push_cast
  constructor <;> intro t <;> linarith

theorem loose_nonneg (X : ℕ) : 0 ≤ looseMean X :=
  div_nonneg (sum_nonneg fun p _ => least_exponent_nonneg p) (by positivity)

theorem loose_bound (X : ℕ) :
    looseMean X ≤ 0.505 * survival X + 0.495 := by
  have localBound (p : ℕ) (v : p ∈ looseRows X) :
      exponent (p+2) ≤ (if p ∈ strictRows X then (0.505:ℝ) else 0) + 0.495 := by
    split
    · linarith only [least_exponent_le_one p]
    · rename_i h
      have u : ¬ closeFactors (p+2) :=
        fun w => h (mem_filter.mpr ⟨(mem_filter.mp v).1,w⟩)
      have t := lt_of_not_ge (mt (cutoff_exponent (by omega : 1 < p+2)).mpr u)
      linarith
  have b := sum_le_sum localBound
  rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr (strict_subset X),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at b
  by_cases z : (looseRows X).card = 0
  · norm_num [looseMean,survival,z]
  have pos : 0 < ((looseRows X).card:ℝ) := by positivity
  rw [looseMean,survival,div_le_iff₀ pos,add_mul,mul_assoc,div_mul_cancel₀ _ pos.ne']
  linarith only [b]

theorem loose_limsup :
    limsup looseMean atTop ≤ 0.505 * limsup survival atTop + 0.495 := by
  rw [← affine_rate (by norm_num : (0:ℝ) < 0.505)]
  exact limsup_le_limsup (Eventually.of_forall loose_bound)
    (isCoboundedUnder_le_of_le atTop loose_nonneg)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall
      (fun X => (by linarith only [survival_le_one X] :
        0.505 * survival X + 0.495 ≤ 1))))

theorem log_to_points (h : 0.52025 ≤ limsup looseMean atTop) :
    0 ≤ limsup (scoreMean 19) atTop := by
  apply score_iff.mpr
  linarith only [h,loose_limsup]

/-- For the full least factor one may bypass the two sieve estimates entirely. -/
theorem half_suffices (h : 1/2 < limsup looseMean atTop) :
    PaperLib.Nat.TwinPrimeConjecture := by
  by_contra last
  have bounded : limsup looseMean atTop ≤ 1/2 := by
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop loose_nonneg)
    rw [TwinSpecification.unbounded] at last
    push Not at last
    obtain ⟨b,hb⟩ := last
    refine eventually_atTop.mpr ⟨b, fun X hx => ?_⟩
    by_cases z : (looseRows X).card = 0
    · norm_num [looseMean,z]
    have l (p : ℕ) (v : p ∈ looseRows X) : exponent (p+2) ≤ 1/2 := by
      obtain ⟨u,hp⟩ := mem_filter.mp (mem_filter.mp v).1
      have t := hb p (hx.trans_lt (inside.mp u).1) hp
      linarith only [composite_value (by omega : 1 < p+2) t]
    have s := sum_le_sum l
    rw [sum_const,nsmul_eq_mul] at s
    rw [looseMean,div_le_iff₀ (by positivity)]
    linarith only [s]
  exact h.not_ge bounded

#print axioms cutoff_exponent
#print axioms loose_bound
#print axioms loose_limsup
#print axioms log_to_points
#print axioms half_suffices
end
end ShiftTest
