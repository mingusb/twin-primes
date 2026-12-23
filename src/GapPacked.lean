import GapAgreement
import VariableScreen

/-! For separated translates, an impostor can change at most one
observation of the entire closed interval. Pre-sifting the 34 marks
is enough to give this separation. This argument includes both
endpoints and also applies to windows with no prime. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical SingleBase
noncomputable section

def Separated (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i + 156 < j

theorem wheel_residue {n : ℕ} (h : preSift n) : n ≡ 10457 [MOD 30030] := by
  have base (p : ℕ) (hp : p ∈ smallPrimes) : n ≡ 10457 [MOD p] := shifted h hp
  have h6 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp
    ⟨base 2 (by decide),base 3 (by decide)⟩
  have h30 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 6 5)).mp
    ⟨h6,base 5 (by decide)⟩
  have h210 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 30 7)).mp
    ⟨h30,base 7 (by decide)⟩
  have h2310 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 210 11)).mp
    ⟨h210,base 11 (by decide)⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2310 13)).mp
    ⟨h2310,base 13 (by decide)⟩

theorem wheel_separated {s : Finset ℕ} (wheel : ∀ n ∈ s, preSift n) : Separated s := by
  intro i hi j hj ij
  have eq := (wheel_residue (wheel i hi)).trans (wheel_residue (wheel j hj)).symm
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt ij) ((Nat.modEq_iff_dvd' ij.le).mp eq)
  omega

def localErrors (t : Screen) (x N n : ℕ) := (bandErrors t x N) ∩ Icc n (n+156)

theorem packed_total {s : Finset ℕ} (sep : Separated s) (t : Screen) (x N : ℕ) :
    (∑ n ∈ s, (localErrors t x N n).card) ≤ (bandErrors t x N).card := by
  have dis : Set.PairwiseDisjoint (↑s : Set ℕ) (localErrors t x N) := by
    intro i hi j hj h
    apply disjoint_left.mpr
    intro r hri hrj
    have a := mem_Icc.mp (mem_inter.mp hri).2
    have b := mem_Icc.mp (mem_inter.mp hrj).2
    rcases lt_or_gt_of_ne h with lt|lt
    · have := sep i hi j hj lt
      omega
    · have := sep j hj i hi lt
      omega
  rw [← card_biUnion dis]
  apply card_le_card
  intro r hr
  obtain ⟨n,_,h⟩ := mem_biUnion.mp hr
  exact (mem_inter.mp h).1

theorem changed_packed {x N : ℕ} {s : Finset ℕ} (t : Screen) (large : 3 ≤ x)
    (extent : ∀ n ∈ s, x < n ∧ n+156 ≤ N) (sep : Separated s) :
    (changed s t).card ≤ (bandErrors t x N).card := by
  apply le_trans _ (packed_total sep t x N)
  rw [changed,card_filter]
  apply sum_le_sum
  intro n hn
  split
  · rename_i h
    apply Nat.succ_le_of_lt
    apply card_pos.mpr
    by_contra empty
    apply h
    intro i hi
    have b := extent n hn
    refine ⟨?_,t.safe _ (by omega)⟩
    intro yes
    by_contra nope
    exact empty ⟨n+i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by omega),yes,nope⟩,
      mem_Icc.mpr (by omega)⟩⟩
  · exact Nat.zero_le _

theorem weighted_packed {x N : ℕ} {s : Finset ℕ} {t : Screen}
    (large : 3 ≤ x) (extent : ∀ n ∈ s, x < n ∧ n+156 ≤ N) (sep : Separated s)
    {f g : ℕ → ℝ} {B : ℝ} (pos : 0 ≤ B)
    (same : ∀ n ∈ s, agrees t n → f n = g n)
    (budget : ∀ n ∈ s, |f n-g n| ≤ B) :
    |(∑ n ∈ s, f n)-(∑ n ∈ s, g n)| ≤ ((bandErrors t x N).card:ℝ) * B := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ n ∈ s, if ¬agrees t n then B else 0 := by
      apply sum_le_sum
      intro n sn
      by_cases a : agrees t n
      · simp [a,same n sn a]
      · simpa only [ite_eq_left a] using budget n sn
    _ = ((changed s t).card:ℝ) * B := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (changed_packed t large extent sep)) pos

theorem variable_packed {N A : ℕ} {s : Finset ℕ} {t : Screen}
    (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N) (wheel : ∀ n ∈ s, preSift n)
    (big : Pom.Large N) (lo : 2 ≤ A) (hi : (A:ℝ) ≤ Pom.bitRange N) (test : Pom.sees t A)
    {f g : ℕ → ℝ} {B : ℝ} (pos : 0 ≤ B)
    (same : ∀ n ∈ s, agrees t n → f n = g n)
    (budget : ∀ n ∈ s, |f n-g n| ≤ B) :
    50 * |(∑ n ∈ s, f n)-(∑ n ∈ s, g n)| ≤
      Pom.ceiling N (Pom.saving (Pom.third N)) * B := by
  have h := weighted_packed le_rfl extent (wheel_separated wheel) pos same budget
  have e : ((bandErrors t 3 N).card:ℝ) ≤ (Pom.rejects A N).card :=
    Nat.cast_le.mpr (card_le_card (Pom.screens test))
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 50)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left e (by norm_num)).trans (Pom.uniform_base lo hi big).le) pos

#print axioms wheel_separated
#print axioms changed_packed
#print axioms weighted_packed
#print axioms variable_packed
end
end PrimeWindows.Gap
