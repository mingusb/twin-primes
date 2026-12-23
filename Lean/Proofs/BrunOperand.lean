module
public import BrunRound

@[expose] public section


namespace PrimeWindows.Brun.Compensated
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def Close (e a x : ℝ) : Prop := 0 ≤ a ∧ |x-a| ≤ e*a

theorem Close.nonnegative {e a x : ℝ} (h : Close e a x) (p : e ≤ 1) : 0 ≤ x := by
  linarith only [(abs_le.mp h.2).1, mul_le_mul_of_nonneg_right p h.1]

theorem Close.add {e a b x y : ℝ} (h : Close e a x) (g : Close e b y) :
    Close e (a+b) (x+y) := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h.2,abs_le.mp g.2]

/-- Conversion of the denominator and the subsequent reciprocal. -/
def Reciprocal (a x : ℝ) := ∃ d : ℝ, R a d ∧ R (1/d) x

theorem reciprocal {a x : ℝ} (p : 0 < a) (r : Reciprocal a x) :
    Close (3/10^16) (1/a) x := by
  obtain ⟨d,m,q⟩ := r
  rw [R,abs_of_pos p,abs_le] at m
  have d0 : 0 < d := by linarith
  rw [R,abs_of_pos (by positivity : 0 < 1/d), abs_le] at q
  have t : 1-12/10^17 ≤ x*d ∧ x*d ≤ 1+12/10^17 := by
    constructor
    · have e := (div_le_iff₀ d0).mp (show (1-12/10^17)/d ≤ x by
        rw [div_eq_mul_one_div]; linarith only [q])
      exact e
    · exact (le_div_iff₀ d0).mp (show x ≤ (1+12/10^17)/d by
        rw [div_eq_mul_one_div]; linarith only [q])
  have x0 : 0 ≤ x := by linarith only [q,show 0 < 1/d by positivity]
  have A := mul_le_mul_of_nonneg_left m.1 x0
  have B := mul_le_mul_of_nonneg_left m.2 x0
  refine ⟨by positivity,?_⟩
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ p
    rw [sub_mul,neg_mul,mul_assoc,div_mul_cancel₀ _ p.ne']
    linarith only [A,B,t]
  · apply le_of_mul_le_mul_right _ p
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ p.ne']
    linarith only [A,B,t]

theorem twin_operand {a b r s x : ℝ} (p : 0 < a) (q : 0 < b)
    (f : Reciprocal a r) (g : Reciprocal b s) (j : R (r+s) x) :
    Close (1/10^15) (1/a+1/b) x := by
  have m := (reciprocal p f).add (reciprocal q g)
  have pos := m.nonnegative (by norm_num)
  rw [R,abs_of_nonneg pos,abs_le] at j
  refine ⟨m.1,?_⟩
  rw [abs_le]
  constructor <;> linarith only [j,abs_le.mp m.2,m.1]

#print axioms twin_operand

end
end PrimeWindows.Brun.Compensated
