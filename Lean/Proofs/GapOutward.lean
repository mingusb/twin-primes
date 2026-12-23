module
public import GapOutwardRows

@[expose] public section


/-! Keep the long tails of SY 3.1082 and 3.1085 untouched.
Inflate only positive comparisons. Every entry in the printed table
is first raised by an entire unit of its last displayed place. -/
namespace PrimeWindows.Gap.FiniteRows
open Finset
noncomputable section

def unitLoss : ℝ := 4/(2^53)

theorem lower_product (xs : List ℝ)
    (h : ∀ x ∈ xs, 1-unitLoss ≤ x) :
    1-xs.length*unitLoss ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have lo : 0 ≤ 1-unitLoss := by norm_num [unitLoss]
    have a := h x (by simp)
    have b := ih (fun y p => h y (by simp [p]))
    rw [List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have d : (1-unitLoss)*(1-(xs.length:ℝ)*unitLoss) ≤ x*xs.prod := by
      have q : 0 ≤ xs.prod := List.prod_nonneg (fun y p => lo.trans (h y (by simp [p])))
      exact (mul_le_mul_of_nonneg_left b lo).trans (mul_le_mul_of_nonneg_right a q)
    linarith only [d,mul_nonneg (Nat.cast_nonneg (α := ℝ) xs.length) (sq_nonneg unitLoss)]

theorem depth (xs : List ℝ) (n : xs.length ≤ 10^8)
    (lo : ∀ x ∈ xs, 1-unitLoss ≤ x) :
    0.999999 ≤ xs.prod := by
  apply le_trans _ (lower_product xs lo)
  have e : (xs.length:ℝ) ≤ 10^8 := by exact_mod_cast n
  unfold unitLoss
  linarith only [e]

theorem cover {exactVal recorded : ℝ} (pos : 0 ≤ exactVal)
    (h : 0.999999*exactVal ≤ recorded) : exactVal ≤ 1.00001*recorded := by
  linarith only [pos,h]

def signed : ℝ := ((entries.map Prod.fst).sum:ℝ)/10^12
def fees : ℝ := ((entries.map Prod.snd).sum:ℝ)/10^12
def tails : ℝ := 1.53+1.25*(0.001+0.110+0.510+1.43+0.031+0.000025)
def ordinary : ℝ := 0.954996331606238

theorem outward {j finite sum err tail : ℝ}
    (decomp : 10^6*j ≤ finite+tail) (range : finite ≤ sum+err)
    (s : sum ≤ signed) (e : 0 ≤ err) (cost : 0.999999*err ≤ fees)
    (t : tail ≤ tails) : j ≤ ordinary := by
  have a := cover e cost
  unfold signed at s
  unfold fees at a
  rw [totals.2.2.1] at s
  rw [totals.2.2.2] at a
  norm_num at s a
  unfold tails at t
  unfold ordinary
  linarith only [decomp,range,s,a,t]

theorem saved : 0.00000799330663 < 0.955004324912873 - ordinary := by
  norm_num [ordinary]

#print axioms depth
#print axioms cover
#print axioms outward
#print axioms saved

end
end PrimeWindows.Gap.FiniteRows
