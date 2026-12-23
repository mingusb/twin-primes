module
public import MirrorStep

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def span (D : ℕ) := log ((D:ℝ)+1)

theorem span_cut {q : ℕ} (p : 0 < q) (D : ℕ) :
    span D - log q ≤ span (D/q) := by
  rw [sub_le_iff_le_add,span,span,←log_mul (by positivity) (by positivity : (q:ℝ) ≠ 0)]
  apply log_le_log (by positivity)
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ D p : D+1 ≤ q * (D/q+1))

theorem harm (D : ℕ) : (harmonic D:ℝ) = ∑ k ∈ Icc 1 D, (k:ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

theorem base (D : ℕ) :
    2 * part ∅ D = 2 * (harmonic D : ℝ) - (harmonic (D/2) : ℝ) := by
  have u : ((Icc 1 D).filter (fun k => ¬ Odd k)) = (Icc 1 (D/2)).image (2*·) := by
    ext k
    rw [mem_filter,mem_image,Nat.not_odd_iff_even,even_iff_two_dvd]
    constructor
    · rintro ⟨m,i,rfl⟩
      rw [mem_Icc] at m
      exact ⟨i,mem_Icc.mpr (by omega),rfl⟩
    · rintro ⟨i,m,rfl⟩
      rw [mem_Icc] at m
      exact ⟨mem_Icc.mpr (by omega),dvd_mul_right _ _⟩
  have s := sum_filter_add_sum_filter_not (Icc 1 D) Odd (fun k => (k:ℝ)⁻¹)
  rw [u,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)] at s
  have r : part ∅ D = ∑ k ∈ Icc 1 D with Odd k, (k:ℝ)⁻¹ :=
    sum_congr rfl fun k m => empty_weight (odds_iff.mp m).1
  simp only [Nat.cast_mul,Nat.cast_ofNat,mul_inv,←Finset.mul_sum] at s
  rw [r,harm,harm]
  linarith only [s]

theorem span_bounds (D : ℕ) :
    span D ≤ (harmonic D:ℝ) ∧ (harmonic D:ℝ) ≤ 1 + span D := by
  refine ⟨by simpa [span] using log_add_one_le_harmonic D,?_⟩
  apply (harmonic_le_one_add_log D).trans
  refine add_le_add le_rfl ?_
  rcases D.eq_zero_or_pos with u|u
  · simp [u,span]
  exact log_le_log (by positivity) (by linarith)

theorem base_bounds (D : ℕ) :
    span D ≤ 2 * part ∅ D ∧ 2 * part ∅ D ≤ span D + 2 + log 2 := by
  have h : (harmonic (D/2) : ℝ) ≤ (harmonic D:ℝ) := by
    rw [harm,harm]
    exact sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.div_le_self D 2)) (fun _ _ _ => by positivity)
  have s := span_bounds D
  have l := (span_cut (by decide : (0:ℕ)<2) D).trans (span_bounds _).1
  norm_num only [Nat.cast_ofNat] at l
  rw [base];constructor <;> linarith


end
end GapTwo.Mirror
