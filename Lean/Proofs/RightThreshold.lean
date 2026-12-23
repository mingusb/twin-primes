module
public import RightBound

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def target : ℝ := 1.84180169704896
def cost (D : ℝ) : ℝ :=
  (1.84180169704896 - (1.834700669441 + coarse) + 2*D/10^18)*(10000060000000000000/2)

theorem iff_cost {D : ℝ} {n : ℕ} : target < offer n D ↔ cost D < (n:ℝ) := by
  unfold target cost offer earned
  constructor <;> intro h <;> linarith only [h]

theorem cutoff :
    cost 1485526895 < 37786380897 ∧ 37786380896 ≤ cost 1485526895 ∧
    cost 526895 < 22936291797 ∧ 22936291796 ≤ cost 526895 := by
  norm_num [cost,coarse]

theorem slope (D : ℝ) : cost D = 22931022815.35734200370036758 + 10.00006*D := by
  norm_num [cost,coarse]
  ring

theorem obey {D : ℝ} {n k : ℕ} {z : ℝ} (a : D ≤ z)
    (h : cost z < (k:ℝ)) (w : k ≤ n) : target < offer n D := by
  rw [iff_cost]
  have t : (k:ℝ) ≤ n := by exact_mod_cast w
  have m : cost D ≤ cost z := by unfold cost; linarith only [a]
  exact lt_of_le_of_lt m (h.trans_le t)

theorem exact_headroom (n : ℕ) :
    target < offer n 1485526895 ↔ 37786380897 ≤ n := by
  rw [iff_cost]
  constructor
  · intro h
    by_contra! t
    have y : (n:ℝ) ≤ 37786380896 := by exact_mod_cast (by omega : n ≤ 37786380896)
    exact h.not_ge (y.trans cutoff.2.1)
  exact fun u => cutoff.1.trans_le (by exact_mod_cast u)

#print axioms exact_headroom
#print axioms slope

end
end PrimeWindows.Brun.Running.Extra
