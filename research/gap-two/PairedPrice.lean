import PairedDemands

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

variable {m X : ℕ} {z C a : ℝ}

theorem price_split (p : 0 < m) (w : m < depth X) (z C t : ℝ) :
    (∑ i ∈ range (depth X), (pieces m X z C i:ℝ) * charge m t (i+1)) =
    (∑ i ∈ range (depth X), (trimmed X m i:ℝ) * charge m t (assign m i)) +
      (portion m X (0.34325-z) 0:ℝ)*charge m t (m+1) := by
  let f (k : ℕ) := if k=m then (portion m X (0.34325-z) 0:ℝ)*charge m t (m+1) else 0
  have v : ∑ k ∈ range (depth X), f k = (portion m X (0.34325-z) 0:ℝ)*charge m t (m+1) := by
    simp [f,w]
  rw [←v,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases u : k=m
  · subst k
    rw [early_free p le_rfl]
    simp [f,pieces]
  simp only [assign,if_neg u,pieces,f,add_zero]
  split
  next h =>
    rw [h,charge,zero_after p le_rfl]
    ring
  next => rfl

theorem value_at (m : ℕ) (p : 0 < Drift.scale X) (a : ℝ) :
    unitAt m X * charge m (a/Drift.scale X) (m+1) =
    Chen.term m a m * resolution X := by
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  have j : 0 < (m.factorial:ℝ) := by positivity
  rw [unitAt,charge,Chen.term,resolution,div_pow,pow_succ (Drift.scale X)]
  field_simp

def frontier (m : ℕ) (a z : ℝ) := 0.34325*full m a + (0.34325-z)*Chen.term m a m

theorem under {d : ℕ} (g : Plan (2*d+1) z C) (p : 0 < a) :
    ∀ᶠ X : ℕ in atTop, -extrapolate (sample X (model (2*d+1) z C X)) (2*d+1)
       (a/Drift.scale X) < frontier (2*d+1) a z * resolution X := by
  let m := 2*d+1
  filter_upwards [valid g,reserved_price p g.pos,goes.eventually (eventually_gt_atTop m),
    large_unit m,Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X b e s h w
  obtain ⟨R,E⟩ := b.1
  rw [shortfall,E.formula,price_split g.pos s,add_right_comm,frontier,add_mul]
  apply add_lt_add_of_lt_of_le (e R E.subset)
  rw [mul_assoc,←value_at m w,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (remaining m X g.cap (w.le.trans h))
    (charge_bounds (by positivity) m (Nat.succ_pos m)).1

#print axioms price_split
#print axioms value_at
#print axioms under
end
end GapTwo.Paired
