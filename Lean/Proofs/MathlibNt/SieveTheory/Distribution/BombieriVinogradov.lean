module
public import MathlibNt.SieveTheory.Liu.LogarithmicIntegral.LiuTrueLiPan

@[expose] public section


/-!
! # MathlibNt.SieveTheory.BombieriVinogradov

The Bombieri--Vinogradov theorem is an analytic literature input in this
development.  This file deliberately states only its standard uniform
average form: it does not manufacture parameter-dependent constants, and its
main term is a genuine logarithmic integral rather than the proxy `x / log x`.

For references see Bombieri, *On the large sieve* (1965), Vinogradov (1965),
or Halberstam--Richert, *Sieve Methods*, Chapter 9.
-/

namespace MathlibNt.SieveTheory.BombieriVinogradov

open Real Finset Filter
open scoped Classical BigOperators

/-- A normalized genuine logarithmic integral:
`2 / log 2 + ∫ t in 2..x, 1 / log t`.  Thus it differs from the literal
integral from `2` to `x` by the fixed additive constant `2 / log 2`; the two
normalizations are asymptotically interchangeable.  This normalization is
chosen so that it dominates `x / log x` for `x ≥ 2`. -/
noncomputable def trueLogarithmicIntegral (x : ℝ) : ℝ :=
  LiuWeight.liuLogarithmicIntegral (2 / Real.log 2) x

/-- The usual prime count through the integer endpoint `x` in the residue
class `l` modulo `q`. -/
def primesInAP (x q l : ℕ) : ℕ :=
  ((range (x + 1)).filter (fun p => p.Prime ∧ p ≡ l [MOD q])).card

/-- The ordinary prime-AP error centered at the genuine logarithmic integral. -/
noncomputable def standardPrimeAPError (x q l : ℕ) : ℝ :=
  (primesInAP x q l : ℝ) - trueLogarithmicIntegral x / Nat.totient q

/-- The maximum standard AP error over canonical reduced residues.  It is
defined as `0` for the empty modulus-zero residue set; modulo `1` its unique
canonical reduced residue is `0`. -/
noncomputable def standardPrimeAPMaxError (x q : ℕ) : ℝ :=
  let S := AnalyticNumberTheory.Sieve.unitResidues q
  if h : S.Nonempty then
    (S.image (fun l => |standardPrimeAPError x q l|)).max'
      (Finset.image_nonempty.mpr h)
  else 0


theorem standardPrimeAPMaxError_one (x : ℕ) :
    standardPrimeAPMaxError x 1 = |standardPrimeAPError x 1 0| := by
  simp [standardPrimeAPMaxError, AnalyticNumberTheory.Sieve.unitResidues]

/-- A reduced residue is bounded by the corresponding canonical maximum. -/
theorem abs_standardPrimeAPError_le_max {x q l : ℕ}
    (hl : l ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    |standardPrimeAPError x q l| ≤ standardPrimeAPMaxError x q := by
  unfold standardPrimeAPMaxError
  dsimp only
  have hS : (AnalyticNumberTheory.Sieve.unitResidues q).Nonempty := ⟨l, hl⟩
  rw [dif_pos hS]
  exact Finset.le_max' ((AnalyticNumberTheory.Sieve.unitResidues q).image
    (fun l => |standardPrimeAPError x q l|)) _
    (Finset.mem_image.mpr ⟨l, hl, rfl⟩)

/-- The prefix maximum occurring in the standard Bombieri--Vinogradov theorem:
first maximize over reduced residues, then over every integer endpoint `y ≤ x`.
The finite set is always nonempty because it contains `y = 0`. -/
noncomputable def standardPrimeAPPrefixMaxError (x q : ℕ) : ℝ :=
  ((range (x + 1)).image (fun y => standardPrimeAPMaxError y q)).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

/-- The endpoint error is one of the terms in the standard prefix maximum. -/
theorem standardPrimeAPMaxError_le_prefixMaxError (x q : ℕ) :
    standardPrimeAPMaxError x q ≤ standardPrimeAPPrefixMaxError x q := by
  unfold standardPrimeAPPrefixMaxError
  exact Finset.le_max'
    ((range (x + 1)).image (fun y => standardPrimeAPMaxError y q)) _
    (Finset.mem_image.mpr ⟨x, by simp, rfl⟩)

/-- The canonical maximal AP error is nonnegative at every modulus, including
the explicitly defined zero endpoint. -/
theorem standardPrimeAPMaxError_nonneg (x q : ℕ) :
    0 ≤ standardPrimeAPMaxError x q := by
  by_cases hS : (AnalyticNumberTheory.Sieve.unitResidues q).Nonempty
  · obtain ⟨l, hl⟩ := hS
    exact (abs_nonneg _).trans (abs_standardPrimeAPError_le_max hl)
  · simp [standardPrimeAPMaxError, hS]

/-- The prefix maximum is nonnegative, since every endpoint maximum is. -/
theorem standardPrimeAPPrefixMaxError_nonneg (x q : ℕ) :
    0 ≤ standardPrimeAPPrefixMaxError x q :=
  (standardPrimeAPMaxError_nonneg x q).trans
    (standardPrimeAPMaxError_le_prefixMaxError x q)




/-- **Standard Bombieri--Vinogradov literature interface.**

For every `A > 0`, a nonnegative logarithmic loss exponent `B` and a positive
constant `C` work uniformly for all sufficiently large endpoints.  For every
modulus this uses the standard nested maxima `max_{y ≤ N} max_{(l,q)=1}`; in
particular it is not the weaker fixed-endpoint assertion.  The sum is over the
genuine moduli `1 ≤ q ≤ floor(N^(1/2) / log(N)^B)` with no reduction of the
classical modulus range.  The finite conventions at `q = 0` and `q = 1` are
explicit above, but `q = 0` is not included in this theorem. -/
def StandardBombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, 2 ≤ N →
        ∑ q ∈ Finset.Icc 1 (LiuWeight.panModulusCutoff N B),
          standardPrimeAPPrefixMaxError N q ≤
            C * (N : ℝ) / Real.log N ^ A


end MathlibNt.SieveTheory.BombieriVinogradov
