module
public import RootClasses

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


def phase (M a n : ℕ) := ((↑((n+(M-a%M))%M)):ℝ)/M
theorem phase_small {M : ℕ} (hm : 0 < M) (a n : ℕ) : |phase M a n| ≤ 1 := by
  unfold phase
  rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
  exact_mod_cast (Nat.mod_lt _ hm).le

theorem next {M : ℕ} (hm : 0 < M) (a n : ℕ) :
    (if n+1 ≡ a [MOD M] then (1:ℝ) else 0)+phase M a (n+1) =
    phase M a n + 1/M := by
  let j := M-a%M
  let t := (n+j)%M
  have ht : t+1 ≤ M := Nat.mod_lt _ hm
  have r : a+j ≡ 0 [MOD M] := by
    show (a+j)%M = 0%M
    rw [← Nat.mod_add_mod,Nat.add_sub_of_le (Nat.mod_lt a hm).le]
    simp
  have z : (n+1+j)%M = (t+1)%M := by
    simp only [t,Nat.mod_add_mod,add_right_comm n 1 j]
  have u : n+1 ≡ a [MOD M] ↔ (t+1)%M = 0 := by
    rw [← z,← Nat.dvd_iff_mod_eq_zero,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (h.add_right j).trans r,
      fun h => Nat.ModEq.add_right_cancel' j (h.trans r.symm)⟩
  have hp : (0 : ℝ) < M := by positivity
  change (if n+1 ≡ a [MOD M] then (1:ℝ) else 0) + ↑((n+1+j)%M)/M = ↑t/M + 1/M
  simp only [u,z]
  rcases ht.eq_or_lt with k|k
  · have q : (t:ℝ)+1 = M := by exact_mod_cast k
    rw [k,Nat.mod_self,ite_eq_left rfl,Nat.cast_zero,zero_div,add_zero,← add_div,q,div_self hp.ne']
  · rw [Nat.mod_eq_of_lt k,ite_eq_right (Nat.succ_ne_zero t),zero_add,Nat.cast_add,Nat.cast_one,add_div]

open MeasureTheory
def Lip (φ : Test) (L : ℝ) :=
  0 ≤ L ∧ ∀ u ∈ Set.Icc (1:ℝ) 2, ∀ v ∈ Set.Icc (1:ℝ) 2,
    |φ.g u - φ.g v| ≤ L*|u-v|

theorem lip (φ : Test) : ∃ L, Lip φ L := by
  have h := φ.smooth.continuous_deriv (by simp)
  obtain ⟨C,c⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn (s:=Set.Icc (1:ℝ) 2))
  refine ⟨C, (norm_nonneg _).trans (c 1 (by norm_num)),?_⟩
  intro u hu v hv
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => φ.smooth.differentiable (by simp) t) c (convex_Icc _ _) hv hu

theorem mass_one (φ : Test) : (∫ u in (1:ℝ)..2, φ.g u) = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero _,φ.normalized]
  intro t ht
  contrapose! ht
  exact Set.Ioo_subset_Ioc_self (φ.inside (subset_tsupport _ ht))

theorem ends (φ : Test) : φ.g 1 = 0 ∧ φ.g 2 = 0 := by
  constructor
  · by_contra h
    exact (lt_irrefl _) (φ.inside (subset_tsupport _ h)).1
  · by_contra h
    exact (lt_irrefl _) (φ.inside (subset_tsupport _ h)).2

#print axioms next
#print axioms lip

end
end PrimeWindows.Gap.RootBasis
