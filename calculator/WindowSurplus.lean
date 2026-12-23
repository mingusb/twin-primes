import LastRows
import TrialScores
import AfterDyadic

/-!
A single-scale test for the six recurrence conclusions.  Compare Song and
Yue, 2612.03065v1, Definitions 3.1092–3.1099 and Lemmas 3.1100, 3.1106,
3.1107, 3.1115.  The estimate on the prime sum is still a hypothesis.
The test never divides by the ordinary mass.  It permits cancellation
between errors at the *same* scale, for the *same* progression and roots.
-/
namespace PrimeWindows.Gap.WindowSurplus
open Finset Filter Extract Progression Localize OneProgression Erase TrialBounds
noncomputable section
set_option maxHeartbeats 1600000

variable {H : Finset ℕ} {x : ℕ} (φ : Test) (c : ℕ → ℕ) (d : Data H x)

/-- Smallest nonnegative majorant of the signed weight at each site. -/
def clipped (n : ℕ) : ℝ := max 0 (d.T n)

theorem least {f : ℕ → ℝ} (n : ℕ) :
    clipped d n ≤ f n ↔ 0 ≤ f n ∧ d.T n ≤ f n := max_le_iff

def saving : ℝ := avg x φ c d.W - avg x φ c (clipped d)
def lost : ℝ := (0.9553671275858655 - Erase.charge φ c d) +
  (avg x φ c d.firstBlock - 0.95500437253125) +
  (avg x φ c d.lastBlock - 0.000356444)

theorem saving_nonneg : 0 ≤ saving φ c d := by
  apply sub_nonneg.mpr
  apply sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left ((least d n).mpr (d.positive n)) (nonnegative φ x n)

theorem budget_identity :
    0.0000063110546155 + saving φ c d - lost φ c d =
      Erase.charge φ c d - avg x φ c (clipped d) := by
  simp only [saving,lost,avg,Data.split_mass,mul_add,sum_add_distrib]
  ring

theorem sufficient (h : lost φ c d < 0.0000063110546155 + saving φ c d) :
    ∃ n ∈ band x c, 1 < (hits H n).card := by
  have gain := sub_pos.mpr h
  rw [budget_identity,sub_pos] at gain
  have clip (n : ℕ) : 0 ≤ clipped d n ∧ d.T n ≤ clipped d n :=
    (least d n).mp le_rfl
  have v := (TrialBounds.transfer d φ c clip).1
  by_contra! few
  apply (gain.trans_le v).not_ge
  apply sum_le_sum
  intro n hn
  exact mul_le_of_le_one_right (mul_nonneg (nonnegative _ _ _) (clip n).1)
    (by exact_mod_cast few n hn)

/-- One success after the tagging threshold per tuple. Different tuples may
use different scales. No assumption on a limiting mean is required. -/
def Test34 : Prop :=
  ∀ H : Finset ℕ, H.card = 34 → ∀ adm : Admissible H,
    ∃ x : ℕ, ready H ≤ level x ∧ ready H + 2 ≤ x ∧
    ∃ φ : Test, ∃ d : Data H x,
      lost φ (chosen adm) d < 0.0000063110546155 + saving φ (chosen adm) d

theorem tags (ok : Test34) : Tagged 34 := by
  intro H card adm
  obtain ⟨x,r,s,φ,d,h⟩ := ok H card adm
  obtain ⟨n,mem,more⟩ := sufficient φ (chosen adm) d h
  obtain ⟨inside,res⟩ := mem_filter.mp mem
  exact ⟨n,lt_of_le_of_lt s (mem_Ioc.mp inside).1,(valid adm _).2 r n res,more⟩

theorem of_limits (source : Erase.Limits) : Test34 := by
  intro H card adm
  obtain ⟨φ,_⟩ := bump (m := 1) (by decide)
  let c := chosen adm
  obtain ⟨D,p,f,l⟩ := source H card adm φ c (Eventually.of_forall fun t => (valid adm t).1)
  obtain ⟨x,⟨u,v⟩,w,g,b⟩ := (((rises.eventually (eventually_ge_atTop (ready H))).and
    (eventually_ge_atTop (ready H+2))).and
    ((p 0.955365 (by norm_num)).and ((f 0.955006 (by norm_num)).and
      (l 0.000358 (by norm_num))))).exists
  refine ⟨x,u,v,φ,D x,?_⟩
  change avg x φ c (D x).firstBlock < _ at g
  change avg x φ c (D x).lastBlock < _ at b
  change lost φ c (D x) < 0.0000063110546155 + saving φ c (D x)
  unfold lost
  linarith only [w,g,b,saving_nonneg φ c (D x)]

theorem results (ok : Test34) :
    5596 ≤ Tally After 0 1000000 ∧ Differences.Rows After := by
  have meet := (tags ok).meets
  exact ⟨Modular.Last.result meet,Differences.all meet⟩

#print axioms budget_identity
#print axioms sufficient
#print axioms of_limits
#print axioms results
end
end PrimeWindows.Gap.WindowSurplus
