module
public import MirrorConvert

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

/- This generalizes Strip.SurvivorAP from (X,2X] to every suffix
(Y,2X]. One prefix maximum pays for all choices of Y. -/
def last (X Y : ℕ) := (Ioc Y (2*X)).filter Nat.Prime
def hits (X Y d : ℕ) := ∑ p ∈ last X Y, if d ∣ p+2 then (1:ℝ) else 0
def cells (X Y d a : ℕ) := ∑ p ∈ last X Y, if p % d = a then (1:ℝ) else 0
def debt (X Y d : ℕ) := hits X Y d - (d.totient:ℝ)⁻¹ * (last X Y).card
def toll (X d : ℕ) := 4 * standardPrimeAPPrefixMaxError (Strip.scale X) d

variable {X Y d a : ℕ}
theorem averaging (p : 0 < d) (h : d ≤ Y) :
    ∑ a ∈ unitResidues d, cells X Y d a = ((last X Y).card:ℝ) := by
  unfold cells
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ last X Y, (1:ℝ) := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨b,pr⟩ := mem_filter.mp hq
      have gt := h.trans_lt (mem_Ioc.mp b).1
      have cop : q.Coprime d :=
        pr.coprime_iff_not_dvd.mpr fun e => gt.not_ge (Nat.le_of_dvd p e)
      have m : q % d ∈ unitResidues d := by
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt q p), ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
        exact cop.symm
      rw [sum_ite_eq, if_pos m]
    _ = _ := by simp

theorem positive_shift (p : 0 < d) (odd : Odd d) :
    d - 2 ∈ unitResidues d ∧ hits X Y d = cells X Y d (d - 2) := by
  rcases eq_or_lt_of_le (show 1 ≤ d from p) with one | gt
  · rw [← one]
    constructor
    · simp [unitResidues]
    · unfold hits cells
      apply sum_congr rfl
      intro q _
      simp [Nat.mod_one]
  have t : 2 ≤ d := gt
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
    (Nat.coprime_self_sub_left t).mpr (Nat.coprime_two_left.mpr odd)⟩, ?_⟩
  apply sum_congr rfl
  intro q _
  have c : d - 2 + 2 ≡ 0 [MOD d] := by
    rw [Nat.sub_add_cancel t, Nat.modEq_zero_iff_dvd]
  have e : d ∣ q+2 ↔ q % d = d-2 := by
    have f : d ∣ q+2 ↔ q ≡ d-2 [MOD d] := by
      rw [←Nat.modEq_zero_iff_dvd]
      exact ⟨fun b => Nat.ModEq.add_right_cancel' 2 (b.trans c.symm),
        fun b => (b.add_right 2).trans c⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (show d-2 < d by omega)] at f
  simp only [e]

theorem split_at (l : Y ≤ 2*X) (h : a ∈ unitResidues d) :
    cells X Y d a = (primesInAP (2*X) d a:ℝ) - primesInAP Y d a := by
  have lt := mem_range.mp (mem_filter.mp h).1
  unfold cells last
  rw [sum_filter]
  have f := prefix_diff (fun q => if q.Prime ∧ q ≡ a [MOD d] then (1:ℝ) else 0)
    (show Y ≤ 2*X by omega)
  rw [sum_boole, sum_boole, sum_boole] at f
  rw [← sum_boole] at f
  rw [← show (∑ q ∈ Ioc Y (2*X), if q.Prime ∧ q ≡ a [MOD d] then (1:ℝ) else 0)
      = (primesInAP (2*X) d a:ℝ) - primesInAP Y d a from f]
  simp only [Nat.ModEq, Nat.mod_eq_of_lt lt, ite_and]

theorem span_ap (l : Y ≤ 2*X) (h : a ∈ unitResidues d) :
    |cells X Y d a - (trueLogarithmicIntegral (2*X) - trueLogarithmicIntegral Y) / d.totient|
      ≤ 2 * standardPrimeAPPrefixMaxError (Strip.scale X) d := by
  rw [split_at l h, show (primesInAP (2*X) d a:ℝ) - primesInAP Y d a -
        (trueLogarithmicIntegral (2*X) - trueLogarithmicIntegral Y) / d.totient =
        standardPrimeAPError (2*X) d a - standardPrimeAPError Y d a by
          unfold standardPrimeAPError
          push_cast
          ring, two_mul (standardPrimeAPPrefixMaxError (Strip.scale X) d)]
  exact (abs_sub _ _).trans (add_le_add (endpoint (X:=X) (2*X) (by unfold Strip.scale; omega) h)
    (endpoint (X:=X) Y (by unfold Strip.scale; omega) h))

theorem suffix (l : Y ≤ 2*X) (p : 0 < d) (h : d ≤ Y) (odd : Odd d) :
    |debt X Y d| ≤ toll X d := by
  unfold toll
  obtain ⟨unit,eq⟩ := positive_shift (X:=X) (Y:=Y) p odd
  have pos : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr p)
  have ident : ∑ a ∈ unitResidues d, (cells X Y d (d-2) - cells X Y d a) =
      d.totient * debt X Y d := by
    rw [sum_sub_distrib, averaging p h, sum_const, nsmul_eq_mul, units,
      debt, eq, mul_sub, mul_inv_cancel_left₀ pos.ne']
  rw [← mul_le_mul_iff_right₀ pos, ← abs_of_pos pos, ← abs_mul, ← ident,
    abs_of_pos pos]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ unitResidues d, 4 * standardPrimeAPPrefixMaxError (Strip.scale X) d := by
      apply sum_le_sum
      intro a ha
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (span_ap l unit)).1,
        (abs_le.mp (span_ap l unit)).2,(abs_le.mp (span_ap l ha)).1,
        (abs_le.mp (span_ap l ha)).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, units]


end
end GapTwo.Mirror
