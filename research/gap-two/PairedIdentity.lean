import ProfileCutoff

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge
open GapTwo.Lift hiding charge
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- Multiply each reading at t by 1+t. This turns every coefficient
of positive degree into the sum of two adjacent counts. -/
def joined (F : ℝ → ℝ) (m : ℕ) (t : ℝ) := extrapolate (fun z => (1+z)*F z) m t

theorem shift_weight (m j : ℕ) (t : ℝ) :
    charge (m+1) t (j+1) =
    t/2^(m+1)*(charge m t j + charge (m+1) t j) := by
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  have p : 0 < (2:ℝ)^(m+1)-1 := (by positivity : 0 < (2:ℝ)^m).trans_le (Lift.step m)
  rw [charge,charge,charge,Lift.shift,Lift.residual,gain,pow_succ t]
  field_simp
  ring

theorem identity (F : ℝ → ℝ) (m : ℕ) (t : ℝ) :
    joined F (m+1) t = extrapolate F (m+1) t -
      t / 2^(m+1) * (extrapolate F m t - extrapolate F (m+1) t) := by
  induction m generalizing t with
  | zero =>
    norm_num [joined,extrapolate]
    ring
  | succ m ih =>
    have g : 0 < (2:ℝ)^(m+1)-1 := (by positivity : 0 < (2:ℝ)^m).trans_le (Lift.step m)
    have b : 0 < (2:ℝ)^(m+1+1)-1 := (by positivity : 0 < (2:ℝ)^(m+1)).trans_le (Lift.step _)
    rw [show joined F (m+1+1) t = (2^(m+1+1)*joined F (m+1) (t/2) -
      joined F (m+1) t)/(2^(m+1+1)-1) from rfl,ih,ih]
    simp only [extrapolate]
    field_simp
    ring

theorem two (F : ℝ → ℝ) (t : ℝ) :
    joined F 1 t = 2*F (t/2) - F t - t*(F t - F (t/2)) := by
  norm_num [joined,extrapolate]
  ring

#print axioms shift_weight
#print axioms identity
#print axioms two
end
end GapTwo.Paired
