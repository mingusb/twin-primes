import GapAgreement

/-! For a test including base two, weighted errors vanish uniformly
even for an expanding family of tests. A fixed power of a divisor
function is allowed by the envelope below. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical SingleBase Real Filter
noncomputable section

/-- A per-translate allowance after normalization by the length. -/
def envelope (C : ℝ) (N : ℕ) : ℝ :=
  exp (log N * (C / log (log N) - 1))

theorem expense {C : ℝ} {N : ℕ} (hi : Pom.Large N) (room : 2*(C+1) ≤ Pom.third N) :
    Pom.benchmark N * envelope C N ≤ exp (-log (log N)) := by
  have L := Pom.triple hi
  have h := Pom.high_second hi
  have p : 0 < log (log N) := by linarith only [h]
  have g := Pom.reserve (show 2048 ≤ log (log N) from by linarith only [h])
  rw [exp_log (show 0 < log N by linarith only [L.2.1])] at g
  have big : log (log N)^2 ≤ log N := by
    have z := mul_le_mul_of_nonneg_right h (sq_nonneg (log (log N)))
    linarith only [g,z,sq_nonneg (log (log N))]
  rw [Pom.benchmark,envelope,rpow_def_of_pos (by linarith only [L.1]),← exp_add,exp_le_exp]
  have gap : (1-Pom.third N/(2*log (log N))) + (C/log (log N)-1) ≤ -1/log (log N) := by
    field_simp
    linarith only [room]
  rw [← mul_add]
  apply (mul_le_mul_of_nonneg_left gap (show 0 ≤ log N by linarith only [L.2.1])).trans
  rw [← mul_div_assoc,div_le_iff₀ p]
  linarith only [big]

theorem cheap_bank {x N : ℕ} {t : Screen} {C : ℝ}
    (hx : 3 ≤ x) (test : usesTwo t) (hi : Pom.Large N) (room : 2*(C+1) ≤ Pom.third N) :
    ((bandErrors t x N).card:ℝ) * envelope C N ≤ exp (-log (log N)) := by
  have h : bandErrors t x N ⊆ errs t N := by
    intro i h
    obtain ⟨a,b⟩ := mem_filter.mp h
    have := mem_Ioc.mp a
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),b⟩
  have l : ((bandErrors t x N).card:ℝ) ≤ (errs t N).card :=
    Nat.cast_le.mpr (card_le_card h)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (expense hi room)
  apply le_trans _ (Pom.sharper hi).le
  linarith only [l,Pom.fixed_base test hi,Nat.cast_nonneg (α:=ℝ) (errs t N).card]

#print axioms expense
#print axioms cheap_bank
end
end PrimeWindows.Gap
