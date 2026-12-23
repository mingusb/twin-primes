import MultiExpense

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

/-- Choose the table before the interval of scales. For every compact
interval bounded away from zero the comparison holds simultaneously
at all scales for each sufficiently large X. -/
theorem simultaneous {x y : ℝ} (s : 0 ≤ x) (u : 0 ≤ y) {a₀ A : ℝ}
    (p : 0 < a₀) (e : a₀ ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∀ a ∈ Set.Icc a₀ A,
    observed X (tableAt x y X) a < critical a y * resolution X := by
  let c := 0.34325*(7/8)*a₀^3
  have w : 0 < c := by unfold c;positivity
  filter_upwards [feasible s u,reserve_tail (p.trans_le e) w 0,
    goes.eventually (eventually_gt_atTop 2),ordered 1,eventually_gt_atTop 1,
    Drift.scale_limit.eventually (eventually_gt_atTop A),depth_small] with X h v j k b l z
  intro a r
  have o := p.trans_le r.1
  have L := (p.trans_le e).trans l
  have Q : 0 < resolution X := div_pos (Moving.positive b) L
  obtain ⟨R,E⟩ := h.1
  have g := labeled x j k b u o r.2 l z
  have f : (∑ q ∈ R, wt (a/Drift.scale X) (carry X q)) ≤
      ∑ q ∈ R, charge 0 (A/Drift.scale X) (carry X q) := by
    apply sum_le_sum
    intro i _
    refine (bounds (by positivity) _).2.trans ?_
    simp only [charge,Lift.residual,gain,one_mul,div_one]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right r.2 L.le) _
  have t : c*(resolution X/Drift.scale X) ≤ 0.34325*(7/8)*a^3*(resolution X/Drift.scale X) := by
    unfold c
    have := r.1
    gcongr
  have d := (add_le_add_right f A).trans_lt (v R E.subset)
  rw [by_labels,E.formula]
  simp only [id_eq]
  linarith only [d,t,g]

def checks (s : ℕ → ℕ → ℕ) (q : ℝ) := supply s ∧ near s ∧ baseCheck s q

theorem all_scales {q : ℝ} (h : 0 ≤ q) :
    ∃ s, checks s q ∧ (∀ᶠ X : ℕ in atTop, bin X (s X) 0 = 0) ∧
      ∀ a₀ A : ℝ, 0 < a₀ → a₀ ≤ A → ∀ᶠ X : ℕ in atTop, ∀ a ∈ Set.Icc a₀ A,
      observed X (s X) a < critical a q * resolution X := by
  refine ⟨tableAt 0 q,⟨adjacent le_rfl h,similar le_rfl h,?base⟩,?empty,fun _ _ p k =>
    simultaneous le_rfl h p k⟩
  case base => simpa using two_base le_rfl h
  case empty =>
    filter_upwards [feasible le_rfl h] with X r
    rw [contents r.1 (Nat.zero_le _),stock]
    simp [whole]

theorem calculator :
    ∃ s, checks s 0.343248 ∧ ∀ᶠ X : ℕ in atTop, bin X (s X) 0 = 0 ∧
      ∀ a ∈ Set.Icc (1/8:ℝ) 4, observed X (s X) a < critical a 0.343248 * resolution X := by
  obtain ⟨s,g,z,e⟩ := all_scales (by norm_num : (0:ℝ) ≤ 0.343248)
  exact ⟨s,g,z.and (e _ _ (by norm_num) (by norm_num))⟩

#print axioms simultaneous
#print axioms all_scales
#print axioms calculator
end
end GapTwo.Multi
