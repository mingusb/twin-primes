module
public import BrunRoom

@[expose] public section


namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- A missing entry is charged at an auxiliary location, not assumed prime.
Using 76n instead of the midpoint keeps this location integral. -/
def fill (a n : ℕ) := a+76*n

def Balanced (n a b z s : ℕ) := n*(a+z) ≤ s ∧ s+n*z ≤ n*b

theorem padded {n m w a q : ℕ} (hit : m ≤ n) (fit : 160*n ≤ w)
    (orig : Balanced m a (a+w) (radial lanes m) q) :
    Balanced n a (a+w) (radial lanes n) (q+(n-m)*fill a n) := by
  let d := n-m
  have h : n=m+d := by unfold d;omega
  have x : n * radial lanes n ≤ m * radial lanes m + 76*n*d := by
    calc
      _ = m * radial lanes n + d * radial lanes n := by rw [← add_mul,← h]
      _ ≤ m * (radial lanes m+38*d) + d*(38*n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (delta h.le)) (Nat.mul_le_mul_left _ radius)
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right d hit]
  obtain ⟨l,r⟩ := orig
  have v : (n-m)*a+m*a=n*a := by rw [← add_mul,Nat.sub_add_cancel hit]
  have u : (n-m)*w+m*w=n*w := by rw [← add_mul,Nat.sub_add_cancel hit]
  unfold d at x
  unfold Balanced fill
  constructor
  · nlinarith only [v,l,x]
  · nlinarith only [v,u,r,x,Nat.mul_le_mul_left (n-m) (show 152*n ≤ w by omega)]

theorem corrected {a b z t : ℕ} {n q : ℕ} (ha : 0 < a) (ht : 0 < t)
    (e : Balanced n a b z q) :
    0 ≤ slope (anchor a b z t) t *
      ((q:ℝ) - n*(anchor a b z t:ℝ)) := by
  obtain ⟨lo,hi⟩ := e
  have rp : 0 < (anchor a b z t:ℝ) := by exact_mod_cast anchor_pos ha b z t
  have up : q ≤ n*(b-z) := by
    rw [Nat.mul_sub]
    exact Nat.le_sub_of_add_le hi
  unfold anchor at rp ⊢
  by_cases k : t ≤ a+z
  · rw [ite_eq_left k] at rp ⊢
    have r : (t:ℝ) ≤ ↑(a+z:ℕ) := by exact_mod_cast k
    apply mul_nonneg _ (sub_nonneg.mpr (by exact_mod_cast lo))
    unfold slope
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r 2) (by norm_num)
  · rw [ite_eq_right k] at rp ⊢
    by_cases k : t ≤ b-z
    · rw [min_eq_left k,max_eq_right ht]
      have tj : 0 < (t:ℝ) := by exact_mod_cast ht
      rw [show slope t t = 0 by unfold slope; field_simp; ring,zero_mul]
    · have w : max 1 (min t (b-z)) ≤ t := by omega
      have y : q ≤ n*(max 1 (min t (b-z))) :=
        up.trans (Nat.mul_le_mul_left _ (by omega))
      apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (by exact_mod_cast y))
      unfold slope
      rw [sub_nonpos,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ rp.le (by exact_mod_cast w) 2) (by norm_num)

#print axioms padded
#print axioms corrected

end
end PrimeWindows.Brun.Repair
