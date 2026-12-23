import MassExact
import FanGain
import UnionGain
import AutoBounds

/-! Change the prices of three disjoint debits in the Chen inequality.
The estimate of the individual prime marks no longer uses a higher
distribution level. All remaining estimates of prime sums are explicit. -/
namespace Calculator.SharpRows
open Real Filter PrimeWindows PrimeWindows.Regions PrimeWindows.Triple
open PrimeWindows.Benchmark PrimeWindows.Benchmark.Overlap SieveDigits
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def C : ℝ := Fan.saving
def J : ℝ := UnionPrice.saving
def onePrice : ℝ := 0.111039 + 1.169696 - SieveWindow.saving10

theorem credits : 0.01670483142510 ≤ C ∧ 0.0099051411393 ≤ J := by
  exact ⟨Fan.gain,UnionPrice.coefficients⟩
theorem head : onePrice < 1.2767665074 := by
  unfold onePrice
  linarith only [SieveWindow.gain]

/-- An inequality between concrete constants. No estimates of primes enter. -/
theorem room : 4*1.288268806639959 <
    Marked.rest+C-onePrice-(K*total-J) := by
  have h := PatternMass.exact_total
  norm_num [Marked.rest,subtotal,K]
  linarith only [h,head,credits.1,credits.2]

def Ordinary : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    Marked.singles x ≤ (onePrice+η)*forecast x

theorem result {res : ℕ → ℝ} (a : Before res) (b : After res C)
    (h : Ordinary) (q : Cost K J) : LargePool 1.288268806639959 := by
  let η := (Marked.rest+C-onePrice-(K*total-J)-4*1.288268806639959)/4
  have e : 0 < η := by unfold η; linarith only [room]
  have gap : 4*1.288268806639959 ≤ (Marked.rest+0.245969-η) - (0.245969-C+η)
        - (onePrice+η) - (K*total-J+η) := by
    unfold η
    linarith only
  filter_upwards [a η e,b η e,h η e,q η e] with x w p s t
  have z := mul_le_mul_of_nonneg_right gap (forecast_ge x)
  rw [sub_mul,sub_mul,sub_mul] at z
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← mul_assoc]
  exact z.trans (by linear_combination w+p+s+t)

theorem retained (l : LargePool 1.288268806639959) (fee : StripPrice 3 4 K) :
    SmallPool 0.35310448789840 := by
  apply certified_floor l fee
  norm_num [debitHi]

theorem strip_room : (0.00771966485563:ℝ) <
    1.288268806639959-K*log (5000/3372) := by
  have q := (PatternMass.ledger 15 (x:=5000/3372) (by decide +kernel)).2.2
  have d : PatternMass.hi 15 (5000/3372) ≤ 393931872294492/10^15 := by decide +kernel
  have u := q.trans ((Rat.cast_le (K:=ℝ)).mpr d)
  push_cast at u
  unfold K
  linarith only [u]

theorem tight (l : LargePool 1.288268806639959) (fee : StripPrice 3372 5000 K) :
    Supply 3372 5000 0.00771966485563 := by
  apply excluded_transfer l fee
  simpa only [Nat.cast_ofNat] using strip_room

#print axioms room
#print axioms result
#print axioms retained
#print axioms tight
