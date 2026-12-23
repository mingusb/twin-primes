import ClassMenu

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H : Finset ℕ} {x : ℕ} {φ : Test} {d : Data H x} {D : ∀ t, Data H t}
open TrialBounds
namespace Selective
open Recompute FiniteRows Renewal Buchstab Knots
open FullRoots


/-- A lower bound can be proved on just one class at a time. -/
theorem per_class (size : H.card=34) {i : ℕ} (hi : i ∈ samples H x)
    (v : Table) (o : Other) (φ : Test) :
    max 0 (score φ (data H v (fun _ => o) x) i) ≤
      avg x φ (fun _ => i) (bank H x v) := by
  refine (dominates φ _ _).trans (sum_le_sum ?_)
  intro n hn
  by_cases z : φ.g (point x n) = 0
  · unfold Localize.normalize
    unfold RootBasis.point at z
    simp only [z,mul_zero,zero_mul,le_refl]
  obtain ⟨s,e⟩ := mem_filter.mp hn
  change n % wheel (cutoff x) = i % wheel (cutoff x) at e
  rw [Nat.mod_eq_of_lt (show i < wheel (cutoff x) from mem_range.mp (mem_filter.mp hi).1)] at e
  exact mul_le_mul_of_nonneg_left
    (enter size v o (φ:=φ) (mem_filter.mpr ⟨s,e.symm ▸ hi,z⟩)) (Localize.nonnegative _ _ _)

theorem portions (size : H.card=34) (adm : Admissible H) {v : Table} {S : Finset ℕ}
    (h : S ⊆ samples H x) {r c : ℝ} (a : r*(samples H x).card ≤ (S.card:ℝ))
    (g : ∀ i ∈ S, ∃ o : Other, c ≤ score φ (data H v (fun _ => o) x) i)
    (p : 0 ≤ c) : r*c ≤ pooledBank φ H x v := by
  rw [pooledBank,pooled]
  rw [le_div_iff₀ (Nat.cast_pos.mpr (count_samples x adm))]
  have k (i) (hi : i ∈ S) : c ≤ avg x φ (fun _ => i) (bank H x v) := by
    obtain ⟨o,t⟩ := g i hi
    exact (t.trans (le_max_right _ _)).trans (per_class size (h hi) v o φ)
  have m := (sum_le_sum k).trans (sum_le_sum_of_subset_of_nonneg h fun _ hi _ =>
    (le_max_left _ _).trans (per_class size hi v unitProbe φ))
  rw [sum_const,nsmul_eq_mul] at m
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right a p).trans m

def Mixture (φ : Test) (H : Finset ℕ) (v : Table) :=
  ∃ r : ℝ, 0 < r ∧ ∃ᶠ x in atTop, ∃ S ⊆ samples H x,
    r*(samples H x).card ≤ (S.card:ℝ) ∧
    ∀ i ∈ S, ∃ o : Other, Good φ (data H v (fun _ => o) x) i

theorem separate (narrow : Narrow φ) (size : H.card=34) (adm : Admissible H)
    {v : Table} (s : Mixture φ H v) : Meets Follows H := by
  obtain ⟨r,p,t⟩ := s
  apply by_bank narrow size adm (v:=v) (show 0 < r*0.00000631105459/2 by positivity)
  apply t.mono
  rintro x ⟨S,h,a,g⟩
  apply (half_lt_self (show 0 < r*(0.00000631105459:ℝ) by positivity)).trans_le
  apply portions size adm h a _ (by norm_num)
  intro i hi
  obtain ⟨o,m⟩ := g i hi
  exact ⟨o,under_either (D:=data H v (fun _ => o)) m⟩

theorem all_separate (w : ∀ H : Finset ℕ, H.card=34 → Admissible H →
    ∃ v : Table, Mixture fixedTest H v) :
    Differences.Rows Follows ∧ Differences.Rows After ∧
    5596 ≤ Tally Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 := by
  have r : Captures Follows := by
    intro H c a
    obtain ⟨v,s⟩ := w H c a
    exact separate fixedNarrow c a s
  have t : Captures After := by
    intro H a adm
    obtain ⟨i,f,j,g,l,d⟩ := r H a adm
    exact ⟨i,f,j,g,l,after_rate d⟩
  exact ⟨Differences.all r,Differences.all t,Modular.Last.result r,Modular.Last.result t⟩

#print axioms portions
#print axioms all_separate

end Selective
end
end PrimeWindows.Gap.Frequency
