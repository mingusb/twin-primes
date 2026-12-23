module
public import GapPartition
public import GapProjectedScore

@[expose] public section


/-! Upper bounds on each moment in parts per million, using the
small-threshold failure first and the other failures second. A bound
on the pooled masses alone would not supply Parts. -/
namespace PrimeWindows.Gap.Split
open Finset Classical
noncomputable section

open Projection

structure Row where
  v : ℝ
  u : ℝ
  f : ℝ
  p : ℝ
  q : ℝ

def low : Row := ⟨0.01392079908,0.01121541628,0.05012641373,0.26317547635,0.15876768854⟩
def grid : Row := ⟨3.17918223682,1.11670305183,2.6770538454,28.0808694707,2.14817264094⟩

structure Parts {P W : ℝ} (m : LossData P W) (l g : Row) : Prop where
  linearV : 10^6 * m.full.h.eV ≤ expense l.v l.p + expense g.v g.p
  linearU : 10^6 * m.full.h.eU ≤ expense l.u l.q + expense g.u g.q

theorem grid_bound :
    expense grid.v grid.p ≤ 55.0937641493 ∧ expense grid.u grid.q ≤ 9.0311467764 := by
  constructor <;> apply Real.sqrt_le_iff.mpr <;> norm_num [grid]

theorem low_bound :
    expense low.v low.p ≤ 0.352934611 ∧ expense low.u low.q ≤ 0.2460527473 := by
  constructor <;> apply Real.sqrt_le_iff.mpr <;> norm_num [low]

theorem expense_total {P W : ℝ} {m : LossData P W} (h : Parts m low grid) :
    2*(m.full.h.eV+m.full.h.eU) ≤ 0.000129447796568 := by
  linarith only [h.linearV,h.linearU,grid_bound.1,grid_bound.2,low_bound.1,low_bound.2]

theorem ends {P W : ℝ} {m : LossData P W} (h : Parts m low grid) :
    0.95537267635115 ≤ P ∧ W ≤ 0.955360496295106 := by
  exact ⟨by linarith only [m.prime,expense_total h,quadratic m], (endpoints m).2⟩

theorem allowance {P W : ℝ} {m : LossData P W} (h : Parts m low grid) :
    (1 + 0.00001274917)*W < P := by
  linarith only [(ends h).1,(ends h).2]

#print axioms grid_bound
#print axioms low_bound
#print axioms expense_total
#print axioms ends
#print axioms allowance

end
end PrimeWindows.Gap.Split
