import GapReserve

/-! The twin window ends at 2x+2 while the gap experiment reaches
2x+156. Extend the error estimate to the latter cutoff before using
one budget in both calculations. -/
namespace SingleBase.PrimeTickets
open Finset SieveKit ShiftTransfer
noncomputable section

set_option exponentiation.threshold 8192

theorem margin4096 {N : ℕ} {s : Screen} (size : N = 2^4096)
    (test : usesTwo s) (skip : Pom.skipsThree s) :
    2^42 * (errs s (N+154)).card ≤ 6*N := by
  have a : bill (N+154) 42 4097 ≤ 10*(N+154) := by
    have v := (modest (N+154) (by decide : 0 < 42) 35).2
    rw [← join (N+154) (by decide : 42 ≤ 4097) (by decide +kernel : 4097 ≤ grow 42 35)] at v
    omega
  have sz : N+154 ≤ 2^4097 := by rw [size];decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N+154 by omega)
  rw [mul_right_comm]
  apply wheel_four (H:=93*2^37) test skip sz (by decide) a
    (WheelMoments.tail_cost 5 32 (by decide) sz)
    (by decide)
  rw [size]
  decide +kernel

#print axioms margin4096
end
end SingleBase.PrimeTickets

namespace PrimeWindows.Gap
open PrimeWindows.Benchmark Finset SieveKit ShiftTransfer ShiftTest SingleBase
noncomputable section

theorem jointly4096 {x : ℕ} {s : Finset ℕ} {t : Screen}
    (size : 2*x+2 = 2^4096) (big : 3 ≤ x) (sub : s ⊆ band x)
    (test : usesTwo t) (skip : Pom.skipsThree t) :
    2^42 * ((pairCount x t - T x) + freeTotal x t s) ≤ 6*(2*x+2) := by
  have inc : bandErrors t x (2*x+2+154) ⊆ errs t (2*x+2+154) := by
    intro n h
    obtain ⟨i,v⟩ := mem_filter.mp h
    have := mem_Ioc.mp i
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),v⟩
  have both := (shared big sub (show 2*x+156 ≤ 2*x+2+154 by omega) skip).trans
    (card_le_card inc)
  exact (Nat.mul_le_mul_left _ both).trans (PrimeTickets.margin4096 size test skip)

theorem brun4096 {x : ℕ} {s : Finset ℕ} {t : Screen}
    (size : 2*x+2 = 2^4096) (big : 3 ≤ x) (sub : s ⊆ band x)
    (test : usesTwo t) (skip : Pom.skipsThree t) :
    (2:ℝ)^42 * (((2*x+2:ℕ):ℝ)*falseMass x t + 4*freeTotal x t s) ≤ 24*((2*x+2:ℕ):ℝ) := by
  have a : (2:ℝ)^42 * (((pairCount x t - T x:ℕ):ℝ) + freeTotal x t s) ≤ 6*((2*x+2:ℕ):ℝ) := by
    exact_mod_cast jointly4096 size big sub test skip
  linarith only [a,(falseMass_price big t).2]

#print axioms jointly4096
#print axioms brun4096
end
end PrimeWindows.Gap
