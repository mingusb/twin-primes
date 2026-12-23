import CrossUpgrade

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

open GapTwo.Multi

theorem alone (d : ℕ) {a z v : ℝ} (p : 0<a) (q : 0<v)
    (h : Paired.threshold (2*d+1) a v ≤ z) :
    ¬requires {⟨d,a,z,none⟩} 0 := by
  rw [←not_lt] at h
  apply mt (fun g : requires {⟨d,a,z,none⟩} 0 => (isolated d p q).mp ?_) h
  intro s e
  filter_upwards [g s e] with X u
  intro j
  apply u
  intro i k
  rw [Set.mem_singleton_iff] at k
  subst i
  exact ⟨(j _ (Set.mem_singleton _)).1,fun b e => by simp at e⟩

def first : Row := ⟨0,1/2,0.03,none⟩
def third : Row := ⟨1,1/2,0.00003,none⟩

theorem first_alone : ¬requires {first} 0 := by
  apply alone 0 (by norm_num) (v:=1) (by norm_num)
  norm_num [Paired.threshold,bonus,leading_term,tri]
  linarith only [first_band.2]

theorem third_alone : ¬requires {third} 0 := by
  apply alone 1 (by norm_num) (v:=1) (by norm_num)
  have e := upper_full (by norm_num : (0:ℝ)<1/2) 3 2 (by norm_num)
  norm_num [account,fee,Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial] at e
  norm_num [Paired.threshold,bonus,leading_term,tri,Nat.factorial]
  linarith only [e]

theorem combined_orders : requires {first,third} 0.000033 := by
  apply upgrade (i:=third) (j:=first) (by simp) (by simp) (by norm_num [third])
    (by norm_num [first]) (by decide)
  have e := below_full (by norm_num : (0:ℝ)<1/2) 3 2
  norm_num [account,fee,Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial] at e
  rw [Paired.coefficient]
  norm_num [third,Row.m,leading_term,tri,Nat.factorial]
  linarith only [e]

theorem example_orders : (∃ s, checks s 0.343248 ∧ ∀ᶠ X : ℕ in atTop, passes {first,third} X (s X)) ∧
    ¬requires {first} 0 ∧ ¬requires {third} 0 ∧ requires {first,third} 0.000033 := by
  refine ⟨compatible_rows (by simp) ?_,first_alone,third_alone,combined_orders⟩
  simp [Row.positive,first,third]

#print axioms alone
#print axioms first_alone
#print axioms third_alone
#print axioms combined_orders
#print axioms example_orders
end
end GapTwo.Cross
