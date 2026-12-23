import ThinDensity

/-! Keep the local inflation cost below 3 in the limit by summing
1/(q-2), including its additive correction, before exponentiating. -/
namespace GapTwo.Sharp
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

def extra (q : ℕ) := 1 / ((q:ℝ)-2) - 1 / q

theorem extra_pos {q : ℕ} (h : 3 ≤ q) : 0 ≤ extra q := by
  have t : (3:ℝ) ≤ q := by exact_mod_cast h
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem telescopes (n : ℕ) :
    (∑ q ∈ Icc 3 (n+2), extra q) = 1 + 1/2 - 1/((n:ℝ)+1) - 1/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,Finset.sum_Icc_succ_top (by omega),ih,extra]
    push_cast
    rw [show (n:ℝ)+2+1-2 = n+1 by ring,show (n:ℝ)+2+1 = n+1+2 by ring,
      show (n:ℝ)+1+1 = n+2 by ring]
    ring

theorem panel_sum {z : ℝ} {X : ℕ} (a : 0 ≤ z) (x : z ≤ X) :
    (∑ q ∈ Barrier.head z, 1/((q:ℝ)-2)) ≤ primeReciprocalSum X + 2 := by
  have s : Barrier.head z ⊆ Icc 3 (X+2) := by
    intro q m
    obtain ⟨h,v,_⟩ := (Barrier.head_iff a).mp m
    exact mem_Icc.mpr ⟨h,(Nat.cast_le.mp (v.trans x)).trans (by omega)⟩
  have i : Barrier.head z ⊆ (range (X+1)).filter Nat.Prime := by
    intro q m
    obtain ⟨_,u,b⟩ := (Barrier.head_iff a).mp m
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (u.trans x))),b⟩
  have y : (∑ q ∈ Barrier.head z, 1/(q:ℝ)) ≤ primeReciprocalSum X :=
    sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => by positivity)
  have t : ∑ q ∈ Barrier.head z, extra q ≤ ∑ q ∈ Icc 3 (X+2), extra q :=
    sum_le_sum_of_subset_of_nonneg s (fun _ m _ => extra_pos (mem_Icc.mp m).1)
  rw [telescopes] at t
  simp only [extra,sum_sub_distrib] at t
  linarith only [t,y,show (0:ℝ) ≤ 1/(X+1:ℝ) by positivity,show (0:ℝ) ≤ 1/(X+2:ℝ) by positivity]

theorem ratio : ∀ᶠ X : ℕ in atTop, primeReciprocalSum X + 2 ≤ log 3 * Drift.scale X := by
  obtain ⟨B,A,h⟩ := mertens_second_theorem
  have p := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<3)).mpr Real.exp_one_lt_three
  have g := (tendsto_const_nhds (x:=A)).div_atTop logX
  filter_upwards [Drift.scale_limit.eventually (eventually_ge_atTop ((B+3)/(log 3-1))),
    g.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_ge_atTop 2] with X b v x
  have e := (abs_le.mp (h X x)).2
  change A / log X < 1 at v
  rw [div_le_iff₀ (by linarith)] at b
  unfold Drift.scale at *
  linarith only [e,b,v]

#print axioms ratio
end
end GapTwo.Sharp
