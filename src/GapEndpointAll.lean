import GapEndpointMass

/-! An unrestricted estimate on the same outer square. A pattern
with many hits is allowed. No hypothesis excluding short gaps occurs. -/
namespace PrimeWindows.Gap.Bare.Price
open Finset Classical Progression
noncomputable section

def lastTest (m : Border) (C : ℝ) :=
  pivots (33*(m.e-34)-m.c^2) (33*m.f-m.c*(m.d-34)) (33*(m.a+34))
    (33*(m.g+34)-(m.d-34)^2) (33*m.b) (33*(C-33))

theorem large_price {m : Border} {C : ℝ} (valid : lastTest m C) (y z v u : ℝ) :
    34*signed y z v u - lower m y z v u ≤ C*y^2 := by
  have nonneg := positive valid v u y
  unfold quad at nonneg
  unfold signed lower
  linarith only [nonneg,sq_nonneg (33*z + m.c*v + (m.d-34)*u)]

theorem full_source : lastTest source 58.484896 := by
  norm_num [lastTest,pivots,source]

theorem full_changed : lastTest changed 58.533419 := by
  norm_num [lastTest,pivots,changed]

theorem all_counts {H : Finset ℕ} {s : Trial H} {m : Border}
    (linked : Linked s m) {C : ℝ} (pos : 0 ≤ C) (ok : lastTest m C)
    (many : H.card = 34) : s.prime - s.total ≤ C * s.pairMass := by
  unfold Trial.prime Trial.total Trial.pairMass energy Trial.pairs
  rw [←sum_sub_distrib,sum_filter,mul_sum]
  apply sum_le_sum
  intro i hi
  have nn := s.measure i hi
  rw [←mul_sub]
  split
  next =>
    obtain ⟨z,u,w,a,b,c⟩ := linked i hi
    rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ nn
    by_cases q : 0 ≤ s.t i
    · have h : (hits H i).card ≤ H.card := card_le_card (filter_subset _ _)
      have count : ((hits H i).card:ℝ) ≤ 34 := by exact_mod_cast (h.trans many.le)
      linarith only [a,b,c,large_price ok (s.y i) z (s.v i) u,mul_le_mul_of_nonneg_left count q]
    exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge q)
      (Nat.cast_nonneg _)).trans (s.ordinary i hi))).trans (mul_nonneg pos (sq_nonneg _))
  next a =>
    rw [mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos nn
    rcases Nat.eq_zero_or_pos (hits H i).card with h|h
    · rw [h,Nat.cast_zero,mul_zero]
      exact sub_nonpos.mpr (s.ordinary _ hi)
    rw [show (hits H i).card = 1 by omega,Nat.cast_one,mul_one]
    exact sub_nonpos.mpr (s.minor _ hi)

def freeMass : ℝ := 0.0000001079

theorem all_floor {H : Finset ℕ} {s : Trial H}
    (linked : Linked s source) (many : H.card = 34)
    (p : 0.9553671275858655 - ε ≤ s.prime) (w : s.total ≤ 0.95536081653125+ε) :
    freeMass < s.pairMass := by
  have h := all_counts linked (by norm_num : (0:ℝ) ≤ 58.484896) full_source many
  unfold ε at p w
  unfold freeMass
  linarith only [h,p,w]

#print axioms large_price
#print axioms all_counts
#print axioms all_floor
end
end PrimeWindows.Gap.Bare.Price
