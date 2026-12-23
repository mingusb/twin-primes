import GapResidueLimit
import GapAllRows

/-! Three subpatterns of T37 from Ju (Theorem 1.6). Two allowed
exceptions per list and four pairs using them. -/
namespace PrimeWindows.Gap.Progression.Smooth
open Finset Classical
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def badEdges (H : Finset ℕ) :=
  (H ×ˢ H).filter fun z => z.1 < z.2 ∧ 31 ∣ z.2-z.1

theorem exception_lower {H : Finset ℕ} (h : H.card = 34) (a : Admissible H) :
    4 ≤ (badEdges H).card := by
  have b : repeats H 31 ⊆ (badEdges H).image Prod.snd := by
    intro y hy
    obtain ⟨l,x,m,lt,d⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨m,l⟩,lt,d⟩,rfl⟩
  exact (minimum_four h a).trans ((card_le_card b).trans card_image_le)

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

theorem minimum :
    IsLeast {n | ∃ H : Finset ℕ, H.card = 34 ∧ Admissible H ∧ (badEdges H).card = n} 4 := by
  refine ⟨⟨choice0,ex0.fits.size,ex0.fits.misses,ex0.tight⟩,?_⟩
  rintro n ⟨H,h,m,rfl⟩
  exact exception_lower h m

def Ternary (P : ℕ → Prop) : Prop :=
  (∃ d ≤ 3600, d ≠ 156 ∧ Regular 29 d ∧ P d) ∨
  (P 372 ∧ P 930) ∨ (P 372 ∧ P 1860) ∨ (P 930 ∧ P 1860)

theorem triangle_rule (P : ℕ → Prop)
    (take : ∀ H, Shape 31 3600 H → ∃ i ∈ H, ∃ j ∈ H, i < j ∧ P (j-i)) :
    Ternary P := by
  by_cases l : ∃ d ≤ 3600, d ≠ 156 ∧ Regular 29 d ∧ P d
  · exact .inl l
  have dich {H : Finset ℕ} {a b : ℕ} (s : Triangle H a b) : P a ∨ P b := by
    obtain ⟨x,h,y,m,lt,p⟩ := take H s.fits
    rcases s.cases x h y m lt with f|e|e
    · apply (l ⟨y-x,(condition s.fits h m lt).1,s.avoids x h y m,⟨by omega,?_⟩,p⟩).elim
      intro q hp dv
      exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (dv.trans f))
    · exact .inl (e ▸ p)
    · exact .inr (e ▸ p)
  have a := dich ex0
  have b := dich ex1
  have c := dich ex2
  exact .inr (by tauto)

theorem three_pairs (src : DHL 34) : Ternary Pair := by
  apply triangle_rule
  intro H s
  obtain ⟨B,late⟩ := cutoff (Icc 1 3600)
  obtain ⟨n,l,a,h,b,m,lt,p,q⟩ := src _ s.size s.misses B
  refine ⟨a,h,b,m,lt,late (n+a) _ (by omega)
    (mem_Icc.mpr ⟨by omega,(condition s h m lt).1⟩) p ?_⟩
  rwa [show n+a+(b-a)=n+b by omega]

theorem three_gaps (src : LocalScores) : Ternary OftenGap := by
  apply triangle_rule
  intro H s
  obtain ⟨a,ha⟩ := recurrence_cutoff (Icc 1 3600)
  obtain ⟨k,hk⟩ := tagged_pair src s.size s.misses s.range (by decide : 0 < 1)
  obtain ⟨n,win,i,mi,j,mj,lt,g⟩ := hk (k+a) (by omega)
  have start := win.1
  have eq : n+j-(n+i) = j-i := by omega
  have u := ha _ _ (by omega) g (mem_Icc.mpr ⟨by omega,eq.le.trans (condition s mi mj lt).1⟩)
  exact ⟨i,mi,j,mj,lt,eq ▸ u⟩

#print axioms minimum
#print axioms three_pairs
#print axioms three_gaps

end
end PrimeWindows.Gap.Progression.Smooth
