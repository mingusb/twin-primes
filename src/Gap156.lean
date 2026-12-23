import GapExchange

/-! Song and Yue, Hexagon 2612.03065v1, Theorem 3.1116 and
Corollary 3.1118. The analytic statement is an explicit premise.
All 34 residues and the conversion to consecutive gaps are checked here. -/
namespace PrimeWindows.Gap
open Finset
def h34 : Finset ℕ :=
  [0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,
   110,116,122,126,132,140,144,146,150,152,156].toFinset

set_option maxHeartbeats 1600000 in
theorem check34 : Admissible h34 := by
  apply lift_check
  decide +kernel

theorem data34 :
    h34.card = 34 ∧ 0 ∈ h34 ∧ 156 ∈ h34 ∧
    (∀ h ∈ h34, h ≤ 156) ∧
    (∀ i ∈ h34, ∀ j ∈ h34, 154 < j-i → i = 0 ∧ j = 156) := by
  decide +kernel

theorem gap156 (songYue : DHL 34) : RecursWithin 156 := by
  apply within (songYue h34 data34.1 check34)
  exact fun _ _ j hj => (Nat.sub_le ..).trans (data34.2.2.2.1 j hj)

/-- The last two terms of Lemma 3.1115, before decimal truncation. -/
noncomputable def quotedRatio : ℝ := 9553671275858655/9553608165312500

theorem ratio34 :
    1.000006605 < quotedRatio ∧ quotedRatio < 1.000006606 ∧ quotedRatio < 34/33 := by
  norm_num [quotedRatio]

#print axioms check34
#print axioms gap156
#print axioms ratio34
end PrimeWindows.Gap

namespace PrimeWindows.Benchmark
open PrimeWindows.Gap ShiftTest
theorem measured156 (g : DHL 34) (k : ℕ) :
    ∃ x > k, 1 - ((misses 156 x).card:ℝ) ≤ (T x:ℝ) := by
  obtain ⟨x,h,w⟩ := gaps_supply (gap156 g) k
  rw [split_near (by decide : 2 ≤ 156)] at w
  exact ⟨x,h,by linarith⟩

theorem forced_other156 (g : DHL 34) (no : ¬PaperLib.Nat.TwinPrimeConjecture) (k : ℕ) :
    ∃ x > k, 1 ≤ (misses 156 x).card := by
  rw [TwinSpecification.unbounded] at no
  push Not at no
  obtain ⟨b,none⟩ := no
  obtain ⟨x,kx,h⟩ := measured156 g (k+b)
  have z : T x = 0 := by
    by_contra! nz
    obtain ⟨p,xp,_,a,c⟩ := (count_pos x).mp (Nat.pos_of_ne_zero nz)
    exact none p (by omega) a c
  rw [z,Nat.cast_zero] at h
  exact ⟨x,by omega,by exact_mod_cast (sub_nonpos.mp h)⟩

#print axioms measured156
#print axioms forced_other156
end PrimeWindows.Benchmark
