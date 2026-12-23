module
public import MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanActualCountCharacters
public import MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowCarrierCorrection

@[expose] public section


/-! Pan--Wang--Ding p.601: the primitive regrouping is (2.4), while
(2.5) is the principal PNT estimate.  The two cofactor screens are (2.6)--(2.8).
This file only supplies exact finite equalities, keeping the whole a-sum. -/
noncomputable section
open scoped BigOperators
open Classical Finset
open AnalyticNumberTheory.LargeSieve
namespace MathlibNt.SieveTheory.LiuWeight

/-- The old level screen becomes precisely the complementary-factor screen.
The conductor's own nonunit zeros are supplied by the primitive character. -/
theorem liuPan_screened_character_eq_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (if n.Coprime q then χ (n : ZMod q) else 0) =
      if n.Coprime (q / χ.conductor) then
        χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
  have hs : (if n.Coprime q then χ (n : ZMod q) else 0) =
      χ (n : ZMod q) := by
    by_cases h : n.Coprime q
    · simp [h]
    · simp [h, χ.map_nonunit ((ZMod.isUnit_iff_coprime n q).not.mpr h)]
  rw [hs, dirichletCharacter_eq_primitive_mul_coprimeIndicator]
  split_ifs <;> simp

/-- Actual primes, not von Mangoldt: change conductor and keep the cofactor. -/
theorem liuPan_coprimePrimePrefix_eq_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (y : ℕ) :
    PanLow.coprimePrimePrefix χ y q =
      PanLow.coprimePrimePrefix χ.primitiveCharacter y (q / χ.conductor) := by
  unfold PanLow.coprimePrimePrefix
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · simpa only [hp, true_and] using liuPan_screened_character_eq_primitive χ n
  · simp [hp]



end MathlibNt.SieveTheory.LiuWeight