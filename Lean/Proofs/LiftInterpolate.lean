module
public import LiftStrict

@[expose] public section


/-! Interpolation on a finite subset of the positive dyadic grid.
Induct directly on the nodes to avoid an extra polynomial dependency. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
noncomputable section

def exactOn (s : Finset ℕ) (t : ℝ) (w : ℕ → ℝ) :=
    ∀ i : ℕ, i < s.card → ∑ j ∈ s, w j * node j ^ i = t^i

theorem different {i j : ℕ} (n : i ≠ j) : node i ≠ node j := by
  have q : StrictAnti node := strictAnti_nat_of_succ_lt (fun k => by
    rw [node_next]; linarith only [node_pos k])
  exact fun e => n (q.injective e)

theorem interpolate (s : Finset ℕ) (t : ℝ) : ∃ w : ℕ → ℝ, exactOn s t w := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,fun i h => False.elim (by simp at h)⟩
  | @insert a s v ih =>
    obtain ⟨w,g⟩ := ih
    let x (j : ℕ) := w j * (t-node a) / (node j-node a)
    let y (j : ℕ) := if j=a then 1-(∑ k ∈ s, x k) else x j
    have h {j : ℕ} (l : j ∈ s) : y j = x j :=
      if_neg (show j ≠ a from fun e => v (e ▸ l))
    refine ⟨y,?_⟩
    intro i
    rw [card_insert_of_notMem v]
    induction i with
    | zero =>
      intro _
      simp only [pow_zero,mul_one,sum_insert v]
      rw [sum_congr (s₂:=s) rfl (fun j b => h b)]
      simp only [y,if_pos rfl,sub_add_cancel]
    | succ i hi =>
      intro l
      have z : ∑ j ∈ insert a s, y j * node j^(i+1) =
          (∑ j ∈ insert a s, y j * node j^i)*node a +
          (∑ j ∈ s, w j * node j^i)*(t-node a) := by
        rw [←sub_eq_iff_eq_add',Finset.sum_mul,←sum_sub_distrib,sum_insert v]
        rw [pow_succ (node a),show y a * (node a ^ i * node a) -
          y a * node a ^ i * node a = 0 by ring,zero_add,Finset.sum_mul]
        apply sum_congr rfl
        intro j m
        have ne := sub_ne_zero.mpr (different (show j ≠ a from fun e => v (e ▸ m)))
        rw [h m,pow_succ]
        unfold x
        field_simp
      rw [z,hi (by omega),g i (by omega),pow_succ];ring


end
end GapTwo.Lift
