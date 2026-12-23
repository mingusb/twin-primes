module
public import GapSigned

@[expose] public section


/-! Rational accounting for the unmodified 98-coordinate weight. The
premises are analytic estimates on limiting quantities. In particular
these theorems do not assert an upper bound on actual consecutive pairs. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

private theorem root_cap {a b : ℝ} (pos : 0 ≤ b) (sq : a^2 ≤ b^2) : a ≤ b := by
  by_contra! q
  nlinarith only [mul_pos (sub_pos.mpr q) (add_pos_of_pos_of_nonneg (pos.trans_lt q) pos),sq]

/-- The mass estimates, rounded outwards. The insertion estimate
uses Y = 0.2866 instead of the larger support for the probe lists. -/
structure MarginInputs (p d : ℝ) where
  v : ℝ
  u : ℝ
  f : ℝ
  eV : ℝ
  eU : ℝ
  ev : eV ^ 2 ≤ 34 * v * 0.00002834404494705
  eu : eU ^ 2 ≤ 34 * u * 0.00000230694032947
  vc : v ≤ 0.00000319310303589
  uc : u ≤ 0.00000112791846810
  fc : f ≤ 0.00000272718025913
  prime : 0.95551662473790042 - 2*(eV+eU) -
    (1.041293*f + 0.968589*u + 2.071447*v) -
    (0.000000417*0.266 + 45*0.0000000646 + 0.00012564/44) ≤ p
  ordinary : d ≤ 0.95500437253125 + 47.41397767397687*v +
    63.92829712585109*u + 48.67273075863209*f

theorem coefficients :
    (34:ℝ)*0.2866*3.5264/33 < 1.041293 ∧
    (34:ℝ)*0.028487899 < 0.968589 ∧
    (34:ℝ)*(0.061007317-0.2866/3477) < 2.071447 := by norm_num

set_option maxHeartbeats 900000 in
theorem improved_score {p d : ℝ} (h : MarginInputs p d) : 1.000010292*d < p := by
  have a : h.eV ≤ 0.000055472386 := root_cap (by norm_num)
    (by linarith only [h.ev,h.vc])
  have b : h.eU ≤ 0.000009405817 := root_cap (by norm_num)
    (by linarith only [h.eu,h.uc])
  linarith only [h.prime,h.ordinary,h.vc,h.uc,h.fc,a,b]

/-- A lower accumulation bound for the signed prime sum and convergence
of ordinary mass suffice. The same translates must carry the net bound. -/
theorem upgrade154 {p d : ℝ} (h : MarginInputs p d)
    (supply : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (s : Finset ℕ) (w t b : ℕ → ℝ),
      (∀ n ∈ s, k < n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧
      (∀ n ∈ s, t n ≤ w n) ∧ (∀ n ∈ s, 2*t n-w n ≤ b n) ∧
      (∑ n ∈ s, w n) ≤ d+ε ∧ p-ε ≤ score s t ∧
      charge s b-credit s w ≤ 0.000010292 * ∑ n ∈ s, w n) : RecursWithin 154 := by
  have a := improved_score h
  apply mixed154 (ε := 0.000010292)
  intro k
  obtain ⟨s,w,t,b,hs,hw,ht,hb,q,r,g⟩ :=
    supply k ((p-1.000010292*d)/3) (by linarith only [a])
  exact ⟨s,w,t,b,hs,hw,ht,hb,by linarith only [q,r,a],g⟩

#print axioms coefficients
#print axioms improved_score
#print axioms upgrade154
end
end PrimeWindows.Gap
