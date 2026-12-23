module
public import GapReserve
public import WideReal

@[expose] public section


/-! Apply one uniform estimate to the actual union of charges. The
composite count covers the far end of every examined gap, while the
price of Brun mass uses only the original pair interval. -/
namespace PrimeWindows.Gap
open PrimeWindows.Benchmark Finset SieveKit ShiftTransfer ShiftTest SingleBase
noncomputable section

theorem wide_band {x N A : ℕ} {t : Screen} (big : 3 ≤ x)
    (high : Pom.Large N) (lo : 2 ≤ A) (hi : (A:ℝ) ≤ Pom.wideRange N) (test : Pom.sees t A) :
    50*((bandErrors t x N).card:ℝ) < Pom.ceiling N (Pom.strongSaving (Pom.third N)) := by
  have inc : bandErrors t x N ⊆ errs t N := by
    intro n h
    obtain ⟨i,v⟩ := mem_filter.mp h
    have := mem_Ioc.mp i
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),v⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inc))
    (by norm_num : (0:ℝ) ≤ 50)).trans_lt (Pom.wide_errors high lo hi test)

theorem wide_joint {x N A : ℕ} {s : Finset ℕ} {t : Screen} (big : 3 ≤ x)
    (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (high : Pom.Large N)
    (lo : 2 ≤ A) (hi : (A:ℝ) ≤ Pom.wideRange N) (test : Pom.sees t A) (skip : Pom.skipsThree t) :
    50*(((pairCount x t - T x:ℕ):ℝ) + freeTotal x t s) <
      Pom.ceiling N (Pom.strongSaving (Pom.third N)) := by
  have a := Nat.cast_le (α:=ℝ) |>.mpr (shared big sub top skip)
  rw [Nat.cast_add] at a
  exact (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 50)).trans_lt
    (wide_band big high lo hi test)

theorem wide_brun_gap {x N A : ℕ} {s : Finset ℕ} {t : Screen} (big : 3 ≤ x)
    (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (high : Pom.Large N)
    (lo : 2 ≤ A) (hi : (A:ℝ) ≤ Pom.wideRange N) (test : Pom.sees t A) (skip : Pom.skipsThree t) :
    50*(((2*x+2:ℕ):ℝ)*falseMass x t + 4*freeTotal x t s) <
      4*Pom.ceiling N (Pom.strongSaving (Pom.third N)) := by
  linarith only [wide_joint big sub top high lo hi test skip,(falseMass_price big t).2]

theorem wide_brun {x A : ℕ} {t : Screen} (big : 3 ≤ x)
    (high : Pom.Large ↑(2*x+2:ℕ)) (lo : 2 ≤ A) (hi : (A:ℝ) ≤ Pom.wideRange ↑(2*x+2:ℕ))
    (test : Pom.sees t A) (skip : Pom.skipsThree t) :
    50*(((2*x+2:ℕ):ℝ)*falseMass x t) < 4*Pom.strongBudget x := by
  linarith only [(falseMass_price big t).2,(Pom.wide_any_base big high lo hi test).2 skip]

def wideBill {x N A : ℕ} {s : Finset ℕ} {t : Screen} (b : ℕ → ℝ)
    (big : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N)
    (high : Pom.Large N) (lo : 2 ≤ A) (hi : (A:ℝ) ≤ Pom.wideRange N) (test : Pom.sees t A)
    (skip : Pom.skipsThree t) (w : Window x) (br : Bounds (falseMass x t))
    (wide : Bounds ((near 156 x).card:ℝ)) (short : Bounds ((near 155 x).card:ℝ))
    (c d u : ℝ) (pc : 0 ≤ c) (pd : 0 ≤ d) (pu : 0 ≤ u) : Bill (charge s b) :=
  reserveBill b big sub top skip w br wide short c d u pc pd pu
    (E:=Pom.ceiling N (Pom.strongSaving (Pom.third N))/50)
    ((le_div_iff₀' (by norm_num : (0:ℝ) < 50)).mpr (wide_band big high lo hi test).le)

#print axioms wide_joint
#print axioms wide_brun_gap
#print axioms wide_brun
#print axioms wideBill
end
end PrimeWindows.Gap
