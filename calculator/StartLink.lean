import StartRows

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open TrialBounds Recompute FiniteRows Renewal Buchstab Knots
variable {D : ∀ t, Data H t}

open OneProgression
theorem chosen_sample (adm : Admissible H) (x : ℕ) :
    chosen adm (cutoff x) ∈ samples H x := by
  obtain ⟨r,b⟩ := (OneProgression.valid adm (cutoff x)).1
  refine mem_filter.mpr ⟨mem_range.mpr r,?_⟩
  intro p hp
  have pr := (Nat.mem_primesLE.mp hp).2
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pr.pos),?_⟩
  intro i hi dv
  have h : p ∣ chosen adm (cutoff x)+i := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← Nat.mod_mod (chosen adm _) p,
      ← Nat.add_mod,Nat.mod_eq_zero_of_dvd dv]
  have m : p ∣ wheel (cutoff x) := dvd_prod_of_mem _ hp
  exact pr.not_dvd_one (by rw [← (b i hi).gcd_eq_one];exact Nat.dvd_gcd h m)

theorem analytic_from_common (adm : Admissible H) (a : Common φ D) :
    Analytic φ (chosen adm) D := by
  obtain ⟨s,o,m,h,g,u⟩ := a
  refine ⟨s,?_,m,h,g,?_⟩
  · filter_upwards [o] with x k
    exact k _ (chosen_sample adm x)
  · filter_upwards [u] with x k
    exact k _ (chosen_sample adm x)

theorem one_band (adm : Admissible H) (φ : Test) (f : ℕ → ℝ) (x : ℕ) :
    (∑ n ∈ site adm x, Localize.normalize φ x n * f n) =
      avg x φ (chosen adm) f := by
  refine sum_subset ?_ ?_
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨Ioo_subset_Ioc_self a,b⟩
  intro n hn missing
  obtain ⟨a,b⟩ := mem_filter.mp hn
  obtain ⟨gt,ce⟩ := mem_Ioc.mp a
  have z : n = 2*x := ce.eq_or_lt.resolve_right fun t =>
    missing (mem_filter.mpr ⟨mem_Ioo.mpr ⟨gt,t⟩,b⟩)
  have xp : 0 < x := by omega
  have j : ((n:ℝ)/x) = 2 := by
    rw [div_eq_iff (by positivity : (x:ℝ) ≠ 0)]
    exact_mod_cast z
  simp [Localize.normalize,j,(ends φ).2]

theorem direct (adm : Admissible H) (φ : Test) (D : ∀ t, Data H t) :
    OneProgression.score adm (fun x n => Localize.normalize φ x n * (D x).W n) =
    fun t => TrialBounds.score t φ (chosen adm) H (D t).W := by
  funext x
  unfold OneProgression.score TrialBounds.score active
  rw [one_band adm φ (D x).W x]
  simp only [mul_assoc]
  rw [one_band adm φ (fun n => (D x).W n * (hits H n).card) x]
  rfl

theorem from_scores (a : ∀ H : Finset ℕ, H.card=34 → ∀ adm : Admissible H,
    ∃ (φ : Test) (D : ∀ t, Data H t), Analytic φ (chosen adm) D) :
    reported := by
  intro H size adm
  obtain ⟨φ,D,h⟩ := a H size adm
  refine ⟨fun x n => Localize.normalize φ x n * (D x).W n,fun x n _ =>
    mul_nonneg (Localize.nonnegative _ _ _) ((D x).positive n).1,?_⟩
  rw [direct]
  have t := (reduced_three φ (chosen adm) D h).1
  change 1.000006605 < oldLimit φ (chosen adm) D
  linarith only [t]

theorem six_from_scores (a : ∀ H : Finset ℕ, H.card=34 → ∀ adm : Admissible H,
    ∃ (φ : Test) (D : ∀ t, Data H t), Analytic φ (chosen adm) D) :
    Differences.Rows After := corollary (from_scores a)
#print axioms six_from_scores

end
end PrimeWindows.Gap.Frequency
