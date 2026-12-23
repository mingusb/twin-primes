import LiftTransfer

/-! Round all but the largest degree down. Give that column the
remainder, preserving the population exactly. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem integer_columns {s : Finset ℕ} {J P T : ℕ} {g : ℕ → ℝ}
    (q : J ∉ s) (v : ∀ j ∈ insert J s, 0 ≤ g j)
    (u : (T:ℝ) + ∑ j ∈ insert J s, g j = P) :
    ∃ V : ℕ → ℕ, (T:ℝ) + ∑ j ∈ insert J s, (V j:ℝ) = P ∧
    ∀ j ∈ s, 0 ≤ g j - (V j:ℝ) ∧ g j - (V j:ℝ) ≤ 1 := by
  let f j := ⌊g j⌋₊
  have l (j : ℕ) (m : j ∈ s) : (f j:ℝ) ≤ g j := Nat.floor_le (v j (mem_insert_of_mem m))
  rw [sum_insert q] at u
  have t : T + ∑ j ∈ s, f j ≤ P := by
    have w : (T:ℝ) + ∑ j ∈ s, (f j:ℝ) ≤ P := by
      linarith only [u,sum_le_sum l,v J (mem_insert_self _ _)]
    exact_mod_cast w
  let V j := if j=J then P - (T + ∑ i ∈ s, f i) else f j
  have eq (j : ℕ) (m : j ∈ s) : V j = f j :=
    if_neg (by rintro rfl;contradiction)
  refine ⟨V,?_,?_⟩
  · have b := sum_congr (s₂:=s) rfl (fun j m => congrArg (Nat.cast : ℕ → ℝ) (eq j m))
    rw [sum_insert q,b,show V J = _ from if_pos rfl,Nat.cast_sub t,Nat.cast_add,Nat.cast_sum]
    ring
  intro j m
  rw [eq j m]
  exact ⟨sub_nonneg.mpr (l j m),sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (g j)).le⟩

theorem rounding_error {s : Finset ℕ} {J K : ℕ} {g : ℕ → ℝ} {V : ℕ → ℕ} {r t : ℝ}
    (u : ∀ j ∈ s, K ≤ j ∧ j < J)
    (a : 0 ≤ t) (b : t ≤ r) (c : r ≤ 1)
    (h : ∑ j ∈ insert J s, g j = ∑ j ∈ insert J s, (V j:ℝ))
    (l : ∀ j ∈ s, 0 ≤ g j - (V j:ℝ) ∧ g j - (V j:ℝ) ≤ 1) :
    let E := (∑ j ∈ insert J s, g j * t^j) - reading (insert J s) V t
    0 ≤ E ∧ E ≤ (s.card:ℝ)*r^K := by
  have q : J ∉ s := fun m => (u J m).2.false
  have e : (∑ j ∈ insert J s, g j * t^j) - reading (insert J s) V t =
      ∑ j ∈ s, (g j - (V j:ℝ)) * (t^j-t^J) := by
    rw [sum_insert q,reading,sum_insert q]
    rw [sum_insert q,sum_insert q] at h
    simp_rw [mul_sub,sub_mul]
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul]
    have H := congrArg (fun z : ℝ => z * t^J) h; simp only [add_mul] at H; linarith only [H]
  dsimp only
  rw [e]
  have z (j : ℕ) (m : j ∈ s) := sub_nonneg.mpr (pow_le_pow_of_le_one a (b.trans c) (u j m).2.le)
  refine ⟨sum_nonneg (fun j m => mul_nonneg (l j m).1 (z j m)),?_⟩
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum (fun j m => (mul_le_of_le_one_left (z j m) (l j m).2).trans ?_)
  exact (sub_le_self _ (pow_nonneg a _)).trans ((pow_le_pow_of_le_one a (b.trans c)
    (u j m).1).trans (pow_le_pow_left₀ a b _))

#print axioms integer_columns
#print axioms rounding_error
end
end GapTwo.Lift
