module
public import GapResidueLimit
public import GapAllRows

@[expose] public section


/-! Three subpatterns of T37 from Ju (Theorem 1.6). Two allowed
exceptions per list and four pairs using them. -/
namespace PrimeWindows.Gap.Progression.Smooth
open Finset Classical
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def badEdges (H : Finset ℕ) :=
  (H ×ˢ H).filter fun z => z.1 < z.2 ∧ 31 ∣ z.2-z.1


structure Triangle (H : Finset ℕ) (a b : ℕ) : Prop where
  fits : Shape 31 3600 H
  tight : (badEdges H).card = 4
  avoids : ∀ x ∈ H, ∀ y ∈ H, y-x ≠ 156
  cases : ∀ x ∈ H, ∀ y ∈ H, x < y →
    (y-x) ∣ (Nat.factorial 29)^2 ∨ y-x = a ∨ y-x = b

-- Delete 0, 1944, 3600 from T37 and translate the first position to zero.
def choice0 : Finset ℕ :=
  [0,360,540,720,840,900,960,990,1080,1140,1170,1200,1260,1320,1350,1368,1380,1500,1512,1530,1560,1620,1680,1710,1740,1800,1890,1920,1980,2040,2160,2340,2520,2880].toFinset

theorem ex0 : Triangle choice0 372 930 :=
  ⟨⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Delete 1320, 1350, 1944 from T37 and translate the first position to zero.
def choice1 : Finset ℕ :=
  [0,360,720,900,1080,1200,1260,1440,1500,1530,1560,1620,1680,1710,1728,1740,1860,1872,1890,1920,1980,2040,2070,2100,2160,2250,2280,2340,2400,2520,2700,2880,3240,3600].toFinset

theorem ex1 : Triangle choice1 372 1860 :=
  ⟨⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Delete 1728, 1872, 1944 from T37 and translate the first position to zero.
def choice2 : Finset ℕ :=
  [0,360,720,900,1080,1200,1260,1320,1350,1440,1500,1530,1560,1620,1680,1710,1740,1860,1890,1920,1980,2040,2070,2100,2160,2250,2280,2340,2400,2520,2700,2880,3240,3600].toFinset

theorem ex2 : Triangle choice2 930 1860 :=
  ⟨⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel,
    by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩


def Ternary (P : ℕ → Prop) : Prop :=
  (∃ d ≤ 3600, d ≠ 156 ∧ Regular 29 d ∧ P d) ∨
  (P 372 ∧ P 930) ∨ (P 372 ∧ P 1860) ∨ (P 930 ∧ P 1860)





end
end PrimeWindows.Gap.Progression.Smooth
