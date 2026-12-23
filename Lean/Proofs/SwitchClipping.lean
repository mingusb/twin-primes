module
public import SwitchGlobal

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

open TwinCharge FactorRange SieveDigits Overlap
attribute [local irreducible] trial area TwinCharge.normal PairBand.saving DoubleSieve.credit


/-- Charge only the deficit after the single subtraction. The variable n
is the tested number, whose primality is not used by this function. -/
def newFee (v : Change) (n : ℕ) :=
  max 0 ((TwinCharge.delta v.orig v.next (n+2):ℝ) - weight v.orig (n+2))
def restoredAt (v : Change) (n : ℕ) :=
  (TwinBins.count v.orig.a v.orig.b (n+2):ℝ) * TwinCharge.delta v.orig v.next (n+2)
def oldFee (v : Change) (n : ℕ) :=
  restoredAt v n + (TwinBins.repair (weight v.next (n+2)):ℝ)
def new20 (x : ℕ) := ∑ n ∈ starts x, newFee (trial x) n

theorem max_id (a b : ℝ) (hb : 0≤b) :
    b + max 0 (-a) - max 0 (b-a) = min b (max 0 a) := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right (by linarith : 0 ≤ -a),max_eq_right (by linarith : 0 ≤ b-a),
        max_eq_left h,min_eq_right hb]
    ring
  · rw [max_eq_left (by linarith : -a ≤ 0),max_eq_right h]
    rcases le_total a b with v|v
    · rw [max_eq_right (by linarith : 0 ≤ b-a),min_eq_right v]
      ring
    · rw [max_eq_left (by linarith : b-a ≤ 0),min_eq_left v]
      ring

theorem clipped (v : Change) (n : ℕ) :
    oldFee v n - newFee v n = min (restoredAt v n) (max 0 (weight v.next (n+2):ℝ)) := by
  have e : (weight v.next (n+2):ℝ) = weight v.orig (n+2) -
      (TwinCharge.delta v.orig v.next (n+2):ℝ) + restoredAt v n := by
    rw [adj v.orig v.next v.lower v.mid v.high v.last v.higher]
    unfold restoredAt
    push_cast
    rfl
  have m (z : ℤ) : (TwinBins.repair z:ℝ) = max 0 (-(z:ℝ)) := by
    by_cases h : 0 ≤ z
    · have a : TwinBins.repair z = 0 := by unfold TwinBins.repair; omega
      rw [a,Nat.cast_zero,max_eq_left (neg_nonpos.mpr (by exact_mod_cast h))]
    have a : (TwinBins.repair z:ℤ) = -z := by unfold TwinBins.repair; omega
    rw [max_eq_right (neg_nonneg.mpr (by exact_mod_cast (le_of_not_ge h)))]
    exact_mod_cast a
  rw [oldFee,newFee,m,←max_id _ _ (by unfold restoredAt; positivity)]
  rw [show restoredAt v n - (weight v.next (n+2):ℝ) =
    TwinCharge.delta v.orig v.next (n+2)-(weight v.orig (n+2):ℝ) by linarith only [e]]

theorem smaller (v : Change) (n : ℕ) : newFee v n ≤ oldFee v n := by
  rw [← sub_nonneg,clipped]
  unfold restoredAt
  positivity

theorem original_majorant (x : ℕ) :
    new20 x ≤ (trial x).pairs x + payment (trial x).next x := by
  unfold new20 Change.pairs payment
  rw [← sum_add_distrib]
  exact sum_le_sum (fun n _ => smaller (trial x) n)

#print axioms clipped
#print axioms original_majorant

end
end Calculator.Switching
