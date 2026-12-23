import PairIntegral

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

/-- The cited evaluation of the terms other than the added positive
pairs. Remove the classical cost of those pairs from the old subtotal. -/
def OtherTerms (M : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop, ∀ r, original x r →
    signed r x + payment r x - pairs r x ≤ (old M - 2*price+η)*forecast x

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

theorem cuts_exist (x : ℕ) (p : 1 < x) : ∃ r, original x r := by
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast p.le
  exact ⟨⟨_,_,_,_,_,Real.rpow_le_rpow_of_exponent_le h (show (0.12313:ℝ) ≤ 0.163 by norm_num),
    Real.rpow_le_rpow_of_exponent_le h (show (0.163:ℝ) ≤ 0.211 by norm_num),
    Real.rpow_le_rpow_of_exponent_le h (show (0.211:ℝ) ≤ 0.264 by norm_num),
    Real.rpow_le_rpow_of_exponent_le h (show (0.264:ℝ) ≤ 0.275 by norm_num)⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem transfer {M z : ℝ} (p : OtherTerms M) (q : PairSieve)
    (num : old M - 2*0.00146264611 ≤ 5*z) : CountLimit z := by
  intro ε h
  have small := initial_cost (d:=1-0.275) (half_pos h) (by norm_num) (by norm_num)
  rw [sub_sub_cancel] at small
  filter_upwards [small,p (ε/2) (half_pos h),q valid (ε/2) (half_pos h),
    eventually_gt_atTop 1] with x init g f hx
  obtain ⟨r,ok⟩ := cuts_exist x hx
  have bound := cover r x
  rw [ok.2.2.2.2] at bound
  have k : old M - 2*saving ≤ 5*z := by linarith only [num,integral_bound]
  have u := forecast_ge x
  linarith only [bound,init,g r ok,f r ok,mul_le_mul_of_nonneg_right k u,mul_nonneg h.le u]

theorem fixed (p : OtherTerms 0.195422655864) (q : PairSieve) :
    CountLimit 3.186442 :=
  transfer p q (by norm_num [old])

theorem refined (p : OtherTerms 0.195338893222) (q : PairSieve) :
    CountLimit 3.186387 :=
  transfer p q (by norm_num [old])

#print axioms valid
#print axioms fixed
#print axioms refined
end
end PrimeWindows.PairBand
