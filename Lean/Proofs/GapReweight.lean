module
public import GapMinimum
public import GapMargin

@[expose] public section


/-! A ten-entry perturbation. The two positive-definite matrix tests
and the analytic moment estimates are external inputs. The numerator is
unchanged. We use the *smaller* weight before testing the corrected gap. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

def shift (v u : ℝ) :=
  (-38445286*v^2 - 2*417272485*v*(v-u) + 1482567660*(v-u)^2)/10^14

def maskPrice (v u : ℝ) :=
  ((11311170040837028-2*96460940794685)*v^2 +
   2*(-6365716519660270-6472652427115+25060692656794)*v*(v-u) +
   (11099692028105092+2*12901790491381)*(v-u)^2)/10^14

theorem shift_terms (v u : ℝ) :
    shift v u = 0.00000609577404*v^2 - 0.0000213059035*v*u + 0.0000148256766*u^2 := by
  unfold shift
  ring

theorem mask_terms (v u : ℝ) :
    maskPrice v u = 47.71119679817067*v^2 + 63.47128479430591*u^2 +
      47.78367129657263*(v-u)^2 := by
  unfold maskPrice
  ring

def whole (vv vu uu : ℝ) :=
  0.00000609577404*vv - 0.0000213059035*vu + 0.0000148256766*uu

theorem full_price {vv vu uu : ℝ}
    (a : vv ≤ 0.9999996643091280721933950)
    (b : 1.0371186296614240941626450 ≤ vu)
    (c : uu ≤ 1.2087457078396161907206750) :
    whole vv vu uu ≤ 0.000001919495508154 := by
  unfold whole
  linarith only [a,b,c]

/-- The source of each moment is Table A.19 or the common mask in
Definition 3.1094. The ordinary input for the original matrix is kept
separate. This theorem needs no estimate for its last two columns. -/
structure Perturbation (p d : ℝ) where
  oldD : ℝ
  h : MarginInputs p oldD
  vv : ℝ
  vu : ℝ
  uu : ℝ
  vc : vv ≤ 0.9999996643091280721933950
  mc : 1.0371186296614240941626450 ≤ vu
  uc : uu ≤ 1.2087457078396161907206750
  ordinary : d ≤ 0.95500437253125 + whole vv vu uu +
    47.71119679817067*h.v + 63.47128479430591*h.u + 47.78367129657263*h.f

private theorem root {a b : ℝ} (pos : 0 ≤ b) (sq : a^2 ≤ b^2) : a ≤ b := by
  by_contra! q
  nlinarith only [mul_pos (sub_pos.mpr q) (add_pos_of_pos_of_nonneg (pos.trans_lt q) pos),sq]

set_option maxHeartbeats 900000 in
theorem reweighted_score {p d : ℝ} (m : Perturbation p d) : 1.0000103672*d < p := by
  have a : m.h.eV ≤ 0.000055472386 := root (by norm_num)
    (by linarith only [m.h.ev,m.h.vc])
  have b : m.h.eU ≤ 0.000009405817 := root (by norm_num)
    (by linarith only [m.h.eu,m.h.uc])
  linarith only [m.h.prime,m.ordinary,m.h.vc,m.h.uc,m.h.fc,a,b,full_price m.vc m.mc m.uc]

theorem reweighted154 {p d : ℝ} (h : Perturbation p d)
    (supply : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (s : Finset ℕ) (w t : ℕ → ℝ),
      (∀ n ∈ s, k < n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧ (∀ n ∈ s, t n ≤ w n) ∧
      (∑ n ∈ s, w n) ≤ d+ε ∧ p-ε ≤ score s t ∧
      charge s (fun n => 2*t n-w n)-credit s w ≤ 0.0000103672 * ∑ n ∈ s, w n) :
    RecursWithin 154 := by
  have a := reweighted_score h
  intro k
  obtain ⟨s,w,t,hs,hw,ht,q,r,g⟩ :=
    supply k ((p-1.0000103672*d)/3) (by linarith only [a])
  apply floor_close t hs
  apply lt_of_le_of_lt (least_net hw ht)
  unfold netMass
  linarith only [q,r,a,g]

#print axioms shift_terms
#print axioms mask_terms
#print axioms full_price
#print axioms reweighted_score
#print axioms reweighted154
end
end PrimeWindows.Gap
