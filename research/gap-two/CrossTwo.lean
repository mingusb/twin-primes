import CrossData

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

theorem isolated (d : ℕ) {a v z : ℝ} (p : 0<a) (q : 0<v) :
    requires {⟨d,a,z,some v⟩} 0 ↔ z < Paired.threshold (2*d+1) a v := by
  rw [←exact_frontier d p q]
  constructor
  · intro g s h b c
    filter_upwards [g s ⟨h,b,c⟩] with X J
    intro k u
    have t : passes {⟨d,a,z,some v⟩} X (s X) := by
      simpa only [passes,Set.mem_singleton_iff,forall_eq, Row.accepts,Row.m,
        Option.mem_some_iff,forall_eq'] using And.intro u k
    have w := J t
    rw [zero_mul] at w
    exact Nat.cast_pos.mp w
  intro g s h
  filter_upwards [g s h.1 h.2.1 h.2.2] with X t
  intro e
  have r := e _ (Set.mem_singleton _)
  rw [zero_mul]
  exact Nat.cast_pos.mpr (t (r.2 v (by simp)) r.1)

def half : Row := ⟨0,1/2,0.03,some 0.10⟩
def quarter : Row := ⟨0,1/4,0.01,some 0.02⟩

theorem not_half : ¬requires {half} 0 := by
  rw [half,isolated _ (by norm_num) (by norm_num)]
  norm_num [Paired.threshold,bonus,leading_term,tri]
  linarith only [first_band.2]

theorem not_quarter : ¬requires {quarter} 0 := by
  have e := upper_full (by norm_num : (0:ℝ)<1/4) 1 4 (by norm_num)
  norm_num [account,fee,Chen.penalty,sum_range_succ,Lift.residual,gain,Nat.factorial] at e
  rw [quarter,isolated _ (by norm_num) (by norm_num)]
  norm_num [Paired.threshold,bonus,leading_term,tri]
  linarith only [e]

theorem combined : requires {half,quarter} 0.012590925944 := by
  have h : 0.012590925944+0.03 < Paired.threshold (2*0+1) (1/2) (transfer (2*0+1) (1/2) (1/4) 0.02) := by
    norm_num [Paired.threshold,bonus,leading_term,tri,transfer]
    linarith only [first_band.1]
  intro s u
  filter_upwards [lower_count u.1 0 (by norm_num) (by norm_num) h] with X r
  intro f
  exact r (f half (by simp)).1 ((f quarter (by simp)).2 0.02 (by simp [quarter]))

theorem example_pair : (∃ s, checks s 0.343248 ∧ ∀ᶠ X : ℕ in atTop, passes {half,quarter} X (s X)) ∧
    ¬requires {half} 0 ∧ ¬requires {quarter} 0 ∧ requires {half,quarter} 0.012590925944 := by
  refine ⟨compatible_rows (by simp) ?_,not_half,not_quarter,combined⟩
  simp [Row.positive,half,quarter]
  norm_num

#print axioms isolated
#print axioms not_half
#print axioms not_quarter
#print axioms combined
#print axioms example_pair
end
end GapTwo.Cross
