module
public import GapReserve
public import SixtyFour

@[expose] public section


/-! Keep the same pair cutoff in the right side even though the gap
test may use the next 154 integers. The constants in the shell bound
leave enough room to do this without changing the final coefficient. -/
namespace SingleBase.PrimeTickets
open Finset SieveKit ShiftTransfer
noncomputable section
set_option exponentiation.threshold 8192

theorem margin64 {N : ℕ} {s : Screen} (test : usesTwo s)
    (low : 2^4095 ≤ N) (high : N+154 ≤ 2^4097) :
    5*2^64*(errs s (N+154)).card ≤ 4*N := by
  have size : N+154 ≤ 2^(182+3*1305) := high
  have c := union64 (k:=22) test size
    (by decide +kernel : 2^91*2^91 = (2:ℕ)^182) (Nat.two_pow_pos 61)
  have h := shells_price (N:=N+154) (by decide +kernel : (2^61)^3 ≤ 2*2^182) 1305
  have a := small_price (N+154) (2^91)
  have b := square_price high (2^91)
  have e := PowerTail.at182 (N+154)
  have m : 2^91*((2^182)^22) ≤ N := le_trans (by decide +kernel) low
  omega

#print axioms margin64
end
end SingleBase.PrimeTickets

namespace PrimeWindows.Gap
open PrimeWindows.Benchmark Finset SieveKit ShiftTransfer ShiftTest SingleBase
noncomputable section
set_option exponentiation.threshold 8192

theorem jointly64 {x : ℕ} {s : Finset ℕ} {t : Screen}
    (low : 2^4095 ≤ 2*x+2) (high : 2*x+156 ≤ 2^4097)
    (big : 3 ≤ x) (sub : s ⊆ band x) (test : usesTwo t) (skip : Pom.skipsThree t) :
    5*2^64 * ((pairCount x t - T x) + freeTotal x t s) ≤ 4*(2*x+2) := by
  have inc : bandErrors t x (2*x+2+154) ⊆ errs t (2*x+2+154) := by
    intro n h
    obtain ⟨i,v⟩ := mem_filter.mp h
    have := mem_Ioc.mp i
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),v⟩
  have both := (shared big sub (show 2*x+156 ≤ 2*x+2+154 by omega) skip).trans
    (card_le_card inc)
  exact (Nat.mul_le_mul_left _ both).trans (PrimeTickets.margin64 test low (by omega))

theorem brun64 {x : ℕ} {s : Finset ℕ} {t : Screen}
    (low : 2^4095 ≤ 2*x+2) (high : 2*x+156 ≤ 2^4097)
    (big : 3 ≤ x) (sub : s ⊆ band x) (test : usesTwo t) (skip : Pom.skipsThree t) :
    5*(2:ℝ)^64 * (((2*x+2:ℕ):ℝ)*falseMass x t + 4*freeTotal x t s) ≤ 16*((2*x+2:ℕ):ℝ) := by
  have a : 5*(2:ℝ)^64 * (((pairCount x t - T x:ℕ):ℝ) + freeTotal x t s) ≤
      4*((2*x+2:ℕ):ℝ) := by
    exact_mod_cast jointly64 low high big sub test skip
  linarith only [a,(falseMass_price big t).2]

theorem screened64 {x : ℕ} {t : Screen} (big : 3 ≤ x)
    (low : 2^4095 ≤ 2*x+2) (high : 2*x+2 ≤ 2^4097)
    (test : usesTwo t) (skip : Pom.skipsThree t) :
    0 ≤ falseMass x t ∧ falseMass x t ≤ 16 / (5*2^64) := by
  have a : 5*(2:ℝ)^64 * ((pairCount x t - T x:ℕ):ℝ) ≤ 4*((2*x+2:ℕ):ℝ) := by
    exact_mod_cast (PrimeTickets.pairs64 test low high big).2 skip
  have b : 0 < ((2*x+2:ℕ):ℝ) := by positivity
  obtain ⟨l,r⟩ := falseMass_price big t
  constructor
  · apply nonneg_of_mul_nonneg_right _ b
    exact (show (0:ℝ) ≤ 2*((pairCount x t - T x:ℕ):ℝ) by positivity).trans l
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ b
  linarith only [a,r]

#print axioms jointly64
#print axioms brun64
#print axioms screened64
end
end PrimeWindows.Gap
