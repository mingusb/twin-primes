import MultiFeasible

namespace GapTwo.Multi
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
open GapTwo.Composite
noncomputable section

/-- The calculator's three upper bounds are test inputs. -/
def trialRows : Set (ℝ × ℝ) := {(1/4,0.05),(1/2,0.12),(1,0.50)}

theorem trial_scales : ∀ z ∈ trialRows, z.1 ∈ Set.Icc (1/4:ℝ) 1 := by
  intro z h
  simp only [trialRows,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl <;> norm_num [Set.mem_Icc]

theorem interval {a b c : ℝ} (p : 0 < a) (h : 4*a ≤ 14)
    (x : b < Composite.lower a 0.343248 11) (y : Composite.upper a 0.343248 11 < c) :
    b < allowance a 0.343248 ∧ allowance a 0.343248 < c :=
  ⟨x.trans (Composite.inside _ p _),
    lt_of_le_of_lt (Composite.ceiling 11 p _ (by push_cast;linarith)) y⟩

set_option maxHeartbeats 1800000 in
theorem trial_prices :
    (0.492528 < allowance (1/4) 0.343248 ∧ allowance (1/4) 0.343248 < 0.492529) ∧
    (1.300174 < allowance 1 0.343248 ∧ allowance 1 0.343248 < 1.300175) := by
  constructor
  · apply interval (by norm_num) (by norm_num) <;>
      norm_num [Composite.lower,Composite.upper,subtotal_formula,leading_term,account,fee,
        Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial,tri]
  · apply interval (by norm_num) (by norm_num) <;>
      norm_num [Composite.lower,Composite.upper,subtotal_formula,leading_term,account,fee,
        Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial,tri]

theorem shift_base {a : ℝ} (x y : ℝ) :
    allowance a (x-y) = allowance a x-y := by rw [allowance,allowance];ring

theorem three_bounds :
    consistent trialRows 0.343248 ∧ forces trialRows 0.343248 0.300174 ∧
    ¬ forces trialRows 0.343248 0.300175 := by
  obtain ⟨⟨h,j⟩,⟨u,v⟩⟩ := trial_prices
  have w := decimal.2
  rw [viable (by norm_num) (by norm_num) trial_scales (by norm_num),
    best_single (by norm_num) (by norm_num) trial_scales (by norm_num) (by norm_num),
    best_single (by norm_num) (by norm_num) trial_scales (by norm_num) (by norm_num)]
  refine ⟨?_,⟨(1,0.50),by simp [trialRows],?_⟩,?_⟩
  · intro z k
    simp only [trialRows,Set.mem_insert_iff,Set.mem_singleton_iff] at k
    rcases k with rfl|rfl|rfl <;> rw [critical,show (0:ℝ)=0.343248-0.343248 by norm_num,shift_base] <;>
      dsimp <;> linarith only [j,w,v]
  · rw [critical,shift_base]
    dsimp
    linarith only [u]
  rintro ⟨z,k,l⟩
  simp only [trialRows,Set.mem_insert_iff,Set.mem_singleton_iff] at k
  rcases k with rfl|rfl|rfl <;> rw [critical,shift_base] at l <;> dsimp at l <;>
    linarith only [j,w,v,l]

#print axioms trial_scales
#print axioms trial_prices
#print axioms three_bounds
end
end GapTwo.Multi
