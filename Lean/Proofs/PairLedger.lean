module
public import PairIntegral

@[expose] public section


/-! Isolate the added portion of Γ₆ in Ibarra Section 10.1. The other
terms are priced by that section. The second input is the local rule
of Lemma 5.1. It needs the checks on both prescribed and added factors.
We keep the analytic inputs visible in every conclusion. -/
namespace PrimeWindows.PairBand
open PrimeWindows.Benchmark PrimeWindows.TwinBins Filter MeasureTheory
noncomputable section

def original (x : ℕ) (r : Cuts) : Prop :=
  r.a = (x:ℝ)^(0.12313:ℝ) ∧ r.b = (x:ℝ)^(0.163:ℝ) ∧
  r.c = (x:ℝ)^(0.211:ℝ) ∧ r.d = (x:ℝ)^(0.264:ℝ) ∧ r.e = (x:ℝ)^(0.275:ℝ)

/-- The added positive pair count. It is a subcount with multiplicity,
not an estimate of the number of twins in a finite sample. -/
def pairs (r : Cuts) (x : ℕ) : ℝ :=
  ∑ p ∈ starts x, if ∀ q ∈ (p+2).primeFactors, r.a ≤ q then
    (count r.a r.b (p+2) : ℝ) * count ((x:ℝ)^(0.24589:ℝ)) r.d (p+2)
    else 0

def price : ℝ := ∫ x in region, 1/(x.1*x.2*(R x.1-x.2)) ∂(volume.prod volume)

/-- Ibarra, end of proof of Theorem D, before the factor 1/5.
Round exp γ down as allowed by the end of Section 9. -/
def old (M : ℝ) : ℝ :=
  (27.4829+0.016609302+5.81637*M)/1.78107212 -
    2*(0.02495757+0.038429937+0.008069424)+5/10^10


/-- Conditions for the twofold correction with s=2.3 and r=3.938. -/
def Eligible : Prop :=
  ((2:ℝ)<2.3 ∧ (2.3:ℝ)<3 ∧ (4:ℝ)/2.3 ≤ 2 ∧ (3:ℝ) ≤ 3.938 ∧
   (3.938:ℝ) ≤ 5 ∧ (2:ℝ) ≤ 3.938*(1-1/2.3)) ∧
  ∀ t u : ℝ, T t → U u →
    (u < t ∧ 2*t < D t ∧ t+2*u < D t ∧ 2 < R t/0.12313 ∧ R t/0.12313 < 4 ∧
     1 < (R t-u)/0.12313 ∧ (R t-u)/0.12313 < 2.3 ∧ 2 ≤ (1-t-u)/(R t-u)) ∧
    ∀ y, y ≤ (R t-u)/2.3 → y < 0.12313 ∧ y < u ∧ t+u+2*y < D t

/-- Analytic input from the first row for h_T and the pair integral
in (9.4). It concerns the positive pair term on the new rectangle only. -/
def PairSieve : Prop :=
  Eligible → ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ r, original x r →
    pairs r x ≤ (2*(price-saving)+η)*forecast x

theorem valid : Eligible :=
  ⟨row_conditions,fun _ _ t u => ⟨supports t u,fun _ v => added t u v⟩⟩





#print axioms valid
end
end PrimeWindows.PairBand
