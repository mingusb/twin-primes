import CrossSelect

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

theorem two_scales :
    requires {half,quarter} 0.012590925944 ∧ ¬requires {half,quarter} 0.012590925945 := by
  refine ⟨combined,?_⟩
  have h : ∀ i ∈ ({half,quarter} : Set Row), Row.positive i := by
    simp [Row.positive,half,quarter]
    norm_num
  have e := upper_full (by norm_num : (0:ℝ)<1/4) 1 4 (by norm_num)
  norm_num [account,fee,Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial] at e
  rw [exact_rule (by simp) (by simp) h (by norm_num)]
  rintro ⟨i,hi,j,hj,t⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [allowance,half,quarter,quota,Row.m,Paired.frontier,splitAt,leading_term,tri,Nat.factorial] at t <;>
    linarith only [t,e,first_band.2]

set_option maxHeartbeats 800000 in
theorem third_band :
    0.000070824124 < 0.34325*generator 3 (1/2) ∧ 0.34325*generator 3 (1/2) < 0.000070824125 := by
  have e := upper_full (by norm_num : (0:ℝ)<1/2) 3 8 (by norm_num)
  have l := below_full (by norm_num : (0:ℝ)<1/2) 3 8
  norm_num [account,fee,Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial] at e l
  rw [Paired.coefficient]
  norm_num [leading_term,tri,Nat.factorial]
  constructor <;> linarith only [l,e]

theorem two_orders :
    requires {first,third} 0.000040824124 ∧ ¬requires {first,third} 0.000040824125 := by
  have h : ∀ i ∈ ({first,third} : Set Row), Row.positive i := by
    simp [Row.positive,first,third]
  constructor
  · apply upgrade (i:=third) (j:=first) (by simp) (by simp) (by norm_num [third])
      (by norm_num [first]) (by decide)
    norm_num [third,Row.m]
    linarith only [third_band.1]
  have e := third_band.2
  rw [Paired.coefficient] at e
  norm_num [leading_term,tri,Nat.factorial] at e
  rw [exact_rule (by simp) (by simp) h (by norm_num)]
  rintro ⟨i,hi,j,hj,t⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [allowance,first,third,quota,Row.m,Paired.frontier,splitAt,leading_term,tri,Nat.factorial] at t <;>
    linarith only [t,e,first_band.2,third_band.2]

#print axioms two_scales
#print axioms third_band
#print axioms two_orders
end
end GapTwo.Cross
