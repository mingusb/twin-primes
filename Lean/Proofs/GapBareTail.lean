module
public import GapBarePrices

@[expose] public section


/-! Apply the signed prime sum without first excluding any gap size.
Only a single retained divisor sum is needed on translates with at
least two hits. This removes the auxiliary lists from the tail test. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

def pairFloor : ℝ := 0.00000019

namespace Trial
variable {H : Finset ℕ} (z : Trial H)

def kept (n : ℕ) := z.y n - z.v n

theorem surplus (many : H.card = 34) :
    z.prime - z.total ≤ 33 * energy z.pairs z.ρ z.kept := by
  unfold prime total energy pairs
  rw [←sum_sub_distrib,sum_filter,mul_sum]
  apply sum_le_sum
  intro i hi
  have m := z.minor i hi
  have μ := z.measure i hi
  rw [←mul_sub]
  split
  next gt =>
    have count : (hits H i).card ≤ H.card := card_le_card (filter_subset _ _)
    have a : (1:ℝ) ≤ (hits H i).card := by exact_mod_cast gt.le
    have b : ((hits H i).card:ℝ) ≤ 34 := by exact_mod_cast count.trans many.le
    have y : z.t i ≤ z.kept i ^ 2 := z.square i hi
    have step : z.t i * (hits H i).card - z.w i ≤ 33 * z.kept i ^ 2 := by
      nlinarith only [m,mul_le_mul_of_nonneg_left y (sub_nonneg.mpr a),
        mul_le_mul_of_nonneg_right b (sq_nonneg (z.kept i))]
    rw [mul_left_comm (33:ℝ)]
    exact mul_le_mul_of_nonneg_left step μ
  next le =>
    rw [mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos μ
    rcases Nat.eq_zero_or_pos (hits H i).card with h|h
    · rw [h,Nat.cast_zero,mul_zero]
      exact sub_nonpos.mpr (z.ordinary _ hi)
    rw [show (hits H i).card = 1 by omega,Nat.cast_one,mul_one]
    exact sub_nonpos.mpr m

theorem retained_mass (many : H.card = 34)
    (prime : 0.9553671275858655 - ε ≤ z.prime)
    (total : z.total ≤ 0.95536081653125 + ε) :
    pairFloor < energy z.pairs z.ρ z.kept := by
  unfold ε at prime total
  unfold pairFloor
  linarith only [prime,total,z.surplus many]

theorem cheap154 {P D : ℝ} (m : Projection.LossData P D)
    (fit : Fit H) {b : ℕ}
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : ∀ n ∈ z.s, b < n) (data : z.Moments P D m.full.h.v) :
    newMass < energy (z.s.filter (fun n => Consecutive n (n+156))) z.ρ z.y := by
  have two (n : ℕ) (hn : n ∈ z.s) := two_or_less fit (late n hn) apart
  apply lt_of_lt_of_le (z.improved two m data)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i h
    obtain ⟨a,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,endpoints fit apart (late _ a) v⟩
  exact fun _ h _ => mul_nonneg (z.measure _ (mem_filter.mp h).1) (sq_nonneg _)

#print axioms surplus
#print axioms retained_mass
#print axioms cheap154
end Trial
end
end PrimeWindows.Gap.Bare
