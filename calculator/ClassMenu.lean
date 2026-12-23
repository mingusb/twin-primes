import ClassRows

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


/-- The outer column is held fixed. The trial at a translate may be
chosen from the entire space of auxiliary columns, masks and probes. -/
def localCost (H : Finset ℕ) (x : ℕ) (v : Table) (n : ℕ) (o : Other) :=
  max 0 (excess (data H v (fun _ => o) x) n)

def bank (H : Finset ℕ) (x : ℕ) (v : Table) (n : ℕ) :=
  ⨆ o : Other, localCost H x v n o

def pooledBank (φ : Test) (H : Finset ℕ) (x : ℕ) (v : Table) :=
  ∑ n ∈ activeSet H φ x, densityAt H φ x n * bank H x v n

def unitProbe : Other := ⟨0,∅,fun _ _ => 1,fun _ => rfl⟩

theorem bank_cap (size : H.card = 34) (v : Table) (o : Other)
    {n : ℕ} (hn : n ∈ activeSet H φ x) :
    localCost H x v n o ≤ if 1 < (hits H n).card then
      58.535337766*((data H v (fun _ => unitProbe) x).y₁ n)^2 else 0 :=
  max_le (by split <;> positivity) (per_cost size (data H v (fun _ => o) x) n hn)

theorem enter (size : H.card=34) (v : Table) (o : Other) {n : ℕ}
    (hn : n ∈ activeSet H φ x) : localCost H x v n o ≤ bank H x v n :=
  le_ciSup (by
    refine ⟨if 1 < (hits H n).card then 58.535337766*((data H v (fun _ => unitProbe) x).y₁ n)^2 else 0, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact bank_cap size v k hn) o

theorem pay_bank (size : H.card=34) (v : Table) (φ : Test) (x : ℕ) :
    pooledBank φ H x v ≤ 58.535337766 *
      (alt φ (data H v (fun _ => unitProbe) x)).pairMass := by
  let : Nonempty Other := ⟨unitProbe⟩
  change _ ≤ 58.535337766 * Bare.energy ((activeSet H φ x).filter fun n => 1 < (hits H n).card)
    (densityAt H φ x) (data H v (fun _ => unitProbe) x).y₁
  rw [Bare.energy,sum_filter,mul_sum]
  apply sum_le_sum
  intro n hn
  have t := ciSup_le (fun o => bank_cap size v o hn)
  refine (mul_le_mul_of_nonneg_left t (density_pos H φ x n)).trans_eq ?_
  split <;> ring

theorem credit (size : H.card=34) (v : Table) (o : ℕ → Other) (x : ℕ) (φ : Test) :
    useful φ (data H v o x) ≤ pooledBank φ H x v := by
  have u := div_le_div_of_nonneg_right
    (sum_le_sum (s:=samples H x) fun i _ => dominates φ (data H v o x) i)
    (by positivity : (0:ℝ) ≤ (samples H x).card)
  rw [←pooled] at u
  exact u.trans (sum_le_sum fun n hn =>
    mul_le_mul_of_nonneg_left (enter size v (o x) hn) (density_pos H φ x n))

theorem by_bank (narrow : Narrow φ) (size : H.card=34) (adm : Admissible H)
    {v : Table} {η : ℝ} (p : 0 < η)
    (t : ∃ᶠ x in atTop, η < pooledBank φ H x v) : Meets Follows H := by
  have b : 0 < η/58.535337766 := by positivity
  have m := outer_valid H v (fun _ => unitProbe)
  have enough := remove_approx b size m
  obtain ⟨K,_,s⟩ := m
  have z : Limited (data H v (fun _ => unitProbe)) := ⟨size,K,s.mono (fun _ k => k.bounded)⟩
  refine general b adm narrow z (t.mono ?_) enough
  intro x a
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 58.535337766),mul_comm]
  exact lt_of_lt_of_le a (pay_bank size v φ x)

#print axioms credit
#print axioms by_bank

end Selective
end
end PrimeWindows.Gap.Frequency
