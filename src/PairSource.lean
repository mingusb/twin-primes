import PairSplit

/-! A pair of prescribed prime factors with no other prime factor below
the cutoff. Use a rectangular version of the first row of Ibarra's
Lemma 5.1 and equation (9.4). The analytic estimate is an explicit
input for arbitrary qualifying rectangles. -/
namespace PrimeWindows.PairBand
open PrimeWindows.Benchmark PrimeWindows.TwinBins Filter MeasureTheory
noncomputable section

def stripRegion (l h a b : ℝ) := Set.Icc l h ×ˢ Set.Icc a b

def strip (l h a b : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ starts x, if ∀ q ∈ (p+2).primeFactors, (x:ℝ)^a ≤ q then
    (TwinBins.count ((x:ℝ)^a) ((x:ℝ)^b) (p+2):ℝ) *
      TwinBins.count ((x:ℝ)^l) ((x:ℝ)^h) (p+2) else 0

def direct (l h a b : ℝ) : ℝ :=
  ∫ x in stripRegion l h a b, 1/(x.1*x.2*(R x.1-x.2)) ∂(volume.prod volume)

def bonus (l h a b : ℝ) : ℝ :=
  ∫ x in stripRegion l h a b, integrand x ∂(volume.prod volume)

def SupportsRow (l h a b : ℝ) : Prop :=
  0.210 ≤ l ∧ l < h ∧ h ≤ 0.275 ∧ 0 < a ∧ a < b ∧ b < l ∧
  ((2:ℝ)<2.3 ∧ (2.3:ℝ)<3 ∧ (4:ℝ)/2.3 ≤ 2 ∧ (3:ℝ) ≤ 3.938 ∧
   (3.938:ℝ) ≤ 5 ∧ (2:ℝ) ≤ 3.938*(1-1/2.3)) ∧
  ∀ t ∈ Set.Icc l h, ∀ u ∈ Set.Icc a b,
    u < t ∧ 2*t < D t ∧ t+2*u < D t ∧ 1 < (R t-u)/a ∧ (R t-u)/a < 2.3 ∧
    2 ≤ (1-t-u)/(R t-u) ∧ ∀ y, y ≤ (R t-u)/2.3 → y < a ∧ y < u ∧ t+u+2*y < D t

/-- Uniform upper sieve on a box using the row s=2.3 of (5.2). -/
def Twofold : Prop :=
  ∀ l h a b : ℝ, SupportsRow l h a b →
    ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      strip l h a b x ≤ (2*(direct l h a b-bonus l h a b)+η)*forecast x

theorem correct_row : SupportsRow 0.24589 0.264 0.12313 0.163 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,row_conditions,?_⟩
  intro t ht u hu
  obtain ⟨a,b,c,_,_,d,e,f⟩ := supports ht hu
  exact ⟨a,b,c,d,e,f,fun _ hy => added ht hu hy⟩

theorem strip_eq {x : ℕ} {r : Cuts} (h : original x r) :
    pairs r x = strip 0.24589 0.264 0.12313 0.163 x := by
  unfold pairs strip
  rw [h.1,h.2.1,h.2.2.2.1]

theorem apply_sieve (q : Twofold) : PairSieve := by
  intro _ η pos
  filter_upwards [q _ _ _ _ correct_row η pos] with x bound r ok
  rw [strip_eq ok]
  exact bound

/-- End of Section 9 and the original pair credit in Section 10.1. -/
def base (L Q J : ℝ) := (27.4829+L)/1.78107212 - 2*(Q+J)+5/10^10

def FirstEight (B : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ r : Cuts,
    r.a = (x:ℝ)^(0.12313:ℝ) → r.b = (x:ℝ)^(0.163:ℝ) →
    r.c = (x:ℝ)^(0.211:ℝ) → r.d = (x:ℝ)^(0.24589:ℝ) →
    r.e = (x:ℝ)^(0.275:ℝ) → signed r x ≤ (B+η)*forecast x

/-- A lower bound for the additional singles in (10.1). -/
def OnePrime (C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ r : Cuts, original x r →
    (2*(price+C)-η)*forecast x ≤ singles r x

/-- The full switched charge of the negative-weight patterns at the new cutoffs. -/
def SwitchedCost (K M : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ r : Cuts, original x r →
    payment r x ≤ (K*M+η)*forecast x

def proceeds (B C K M : ℝ) := B - 2*C + K*M

theorem cost {B C K M : ℝ} (a : FirstEight B) (b : OnePrime C) (m : SwitchedCost K M)
    (η : ℝ) (pos : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ r, original x r →
    signed r x + payment r x - pairs r x ≤
      (proceeds B C K M - 2*price+η)*forecast x := by
  have p : 0 < η/3 := by positivity
  filter_upwards [a _ p,b _ p,m _ p,eventually_ge_atTop 1] with x g f z hx r hr
  obtain ⟨lo,hi⟩ := cut_range hx hr
  have first := g (before r lo hi) hr.1 hr.2.1 hr.2.2.1 rfl hr.2.2.2.2
  rw [split_cost r x lo hi]
  unfold proceeds
  linarith only [first,f r hr,z r hr]

theorem separate {M : ℝ} (a : FirstEight (base 0.016609302 0.02495757 0.008069424))
    (b : OnePrime 0.038429937) (m : SwitchedCost (5.81637/1.78107212) M) :
    OtherTerms M := by
  intro η pos
  filter_upwards [cost a b m η pos] with x h r hr
  convert h r hr using 1
  unfold old proceeds base
  ring

theorem main_cited (a : FirstEight (base 0.016609302 0.02495757 0.008069424))
    (b : OnePrime 0.038429937) (m : SwitchedCost (5.81637/1.78107212) 0.195422655864)
    (q : Twofold) : CountLimit 3.186442 :=
  fixed (separate a b m) (apply_sieve q)

#print axioms correct_row
#print axioms cost
#print axioms main_cited
end
end PrimeWindows.PairBand
