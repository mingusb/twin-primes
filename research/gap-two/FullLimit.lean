import AllPenalties

namespace GapTwo.Moments
open Filter Finset Real Classical
open scoped Topology
noncomputable section

theorem all_penalties {c ε : ℝ} (v : 0 ≤ c) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      penalty (c/Drift.scale X) X ≤ (5.6*(exp c - 1)+ε) * Sharp.size X := by
  let B := 5.6014 * exp (2*c) + 1
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const B
  rw [zero_mul] at t
  obtain ⟨n,p⟩ := (t.eventually (gt_mem_nhds e)).exists
  filter_upwards [finite n v,Tilt.critical (show 0 ≤ 2*c by positivity) zero_lt_one,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h g l
  have z : 0 ≤ Sharp.size X := by unfold Sharp.size;positivity
  rw [mul_div_assoc] at g
  rw [add_mul]
  refine (split (div_nonneg v l.le) X n).trans (add_le_add h ?_)
  refine (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (1/2:ℝ)^n)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right p.le z

theorem criterion {c ε : ℝ} (v : 0 ≤ c) (e : 0 < ε)
    (g : ∀ N : ℕ, ∃ X ≥ N, (5.6*(exp c - 1)+ε)*Sharp.size X <
      Soft.mass (c/Drift.scale X) X) : Shared.Goal := by
  obtain ⟨k,w⟩ := eventually_atTop.mp (all_penalties v e)
  intro N
  obtain ⟨X,m,b⟩ := g (max N k)
  have f := (w X ((le_max_right _ _).trans m)).trans_lt b
  rw [penalty] at f
  have t : 0 < (Soft.twins X).card :=
    Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [f])
  obtain ⟨p,a⟩ := card_pos.mp t
  obtain ⟨i,d⟩ := mem_filter.mp a
  obtain ⟨s,u⟩ := mem_filter.mp i
  exact ⟨p,((le_max_left _ _).trans m).trans_lt (mem_Ioc.mp s).1,u,d⟩

theorem score_floor {c ε : ℝ} (v : 0 ≤ c) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      Soft.mass (c/Drift.scale X) X - 2*(5.6*(exp c - 1)+ε) * Sharp.size X ≤
        Every.score (c/Drift.scale X) X := by
  filter_upwards [all_penalties v e] with X w
  rw [Every.geometric_eq]
  rw [penalty] at w
  linarith only [w]

#print axioms all_penalties
#print axioms criterion
#print axioms score_floor
end
end GapTwo.Moments
