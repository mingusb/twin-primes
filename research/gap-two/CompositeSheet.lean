import CompositeRule

namespace GapTwo.Composite
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

/-- At step n+1 each sum uses the same last pair of neighbor counts. -/
def lower (a q : ℝ) (n : ℕ) :=
  q + (0.34325*account 0 a (n+1) + 0.34325*subtotal 1 a (n+1))/a

def upper (a q : ℝ) (n : ℕ) :=
  lower a q n + 0.68650 * (fee 0 a (n+1) + fee 1 a n) / a

theorem inside (n : ℕ) {a : ℝ} (p : 0 < a) (q : ℝ) :
    lower a q n < allowance a q := by
  rw [allowance,lower]
  gcongr
  · exact below_full p 0 _
  · exact subtotal_lt 1 _ p

theorem ceiling (n : ℕ) {a : ℝ} (p : 0 < a) (q : ℝ) (h : 4*a ≤ (n:ℝ)+3) :
    allowance a q ≤ upper a q n := by
  have g := upper_full p 0 (n+1) (by push_cast;linarith)
  have f := upper_full p 1 n (by push_cast;linarith)
  rw [upper,lower,subtotal_formula,allowance,coefficient,add_assoc,←add_div]
  apply add_le_add_right
  exact div_le_div_of_nonneg_right (by linarith only [g,f]) p.le

theorem trial (n : ℕ) {a : ℝ} (p : 0 < a) :
    ∀ᶠ X : ℕ in atTop,
    lower a 0.343248 n * forecast X - 2*Drift.scale X/a*drop a X < (Soft.twins X).card := by
  filter_upwards [force p (inside n p 0.343248),Chen.chen] with X h w
  exact sub_lt_iff_lt_add.mpr (h w)

theorem eleven : 0.691103428057 < lower (1/2) 0.343248 11 ∧
    upper (1/2) 0.343248 11 < 0.691103428058 := by
  rw [upper,lower,subtotal_formula,leading_term]
  norm_num [account,fee,Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial,tri]

#print axioms inside
#print axioms ceiling
#print axioms trial
#print axioms eleven
end
end GapTwo.Composite
