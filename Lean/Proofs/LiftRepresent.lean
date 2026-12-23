module
public import LiftReserve

@[expose] public section


namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def representation (s : Finset ℕ) (n : ℕ) (r C : ℝ) (w : ℕ → ℝ) :=
  (∑ j ∈ s, w j) = 1 ∧
  (∀ i : ℕ, i < n → ∑ j ∈ s, w j * (r/2^i)^j = 1) ∧
  ∀ j ∈ s, |w j| * r^j ≤ C

theorem scaling (r : ℝ) (j i : ℕ) :
    (r/2^i)^j = r^j * node j^i := by
  rw [div_pow,node,div_pow,one_pow,←pow_mul,←pow_mul,mul_comm j i]
  ring

theorem represent {s : Finset ℕ} {J : ℕ} {r : ℝ} {p q : ℕ → ℝ}
    (k : 0 < J) (u : ∀ j ∈ s, j < J) (a : 0 < r) (b : r ≤ 1)
    (xp : exactOn s 1 p) (xq : exactOn s (node J) q)
    (small : weightSize s p q * r ≤ 1/2) :
    ∃ w, representation (insert J s) s.card r (weightSize s p q) w := by
  let t := reserve s J r p q
  let w (j : ℕ) := if j=J then t/r^J else (p j - t*q j)/r^j
  have l {j : ℕ} (v : j ∈ s) : w j = (p j - t*q j)/r^j :=
    if_neg (u j v).ne
  have y : w J = t/r^J := if_pos rfl
  have ne : J ∉ s := fun h => (u J h).false
  obtain ⟨f,g⟩ := reserve_limit k u a b small
  have tg : |t| ≤ 1 := g
  refine ⟨w,?_,?_,?_⟩
  · have z : t*(1-adjustment s J r q) = r^J-adjustment s J r p :=
      (div_mul_cancel₀ _ f.ne')
    have h : (∑ j ∈ s, w j)*r^J = adjustment s J r p - t*adjustment s J r q := by
      rw [Finset.sum_mul,adjustment,adjustment,Finset.mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro j v
      rw [l v,pow_sub₀ _ a.ne' (u j v).le]
      field_simp
    rw [sum_insert ne,y]
    apply mul_right_cancel₀ (by positivity : (r:ℝ)^J ≠ 0)
    rw [add_mul,div_mul_cancel₀ _ (by positivity),h]
    linarith only [z]
  · intro i vi
    have h : (∑ j ∈ s, w j * (r/2^i)^j) =
        (∑ j ∈ s, p j * node j^i) - t*∑ j ∈ s, q j * node j^i := by
      rw [Finset.mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro j v
      rw [l v,scaling r]
      field_simp
    rw [sum_insert ne,y,h,xp i vi,xq i vi,scaling r J i,one_pow]
    field_simp
    ring
  intro j v
  rcases mem_insert.mp v with e|e
  · subst j
    rw [y,abs_div,abs_of_pos (by positivity : 0 < r^J),div_mul_cancel₀ _ (by positivity)]
    exact tg.trans (weight_ge_one _ _ _)
  rw [l e,abs_div,abs_of_pos (by positivity : 0 < r^j),div_mul_cancel₀ _ (by positivity)]
  have d : |t*q j| ≤ |q j| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) tg
  refine (abs_sub _ _).trans ((add_le_add (le_refl _) d).trans ?_)
  exact le_add_of_nonneg_of_le (by norm_num) (single_le_sum (f:=fun i => |p i|+|q i|)
    (fun _ _ => by positivity) e)

theorem weights_exist {s : Finset ℕ} {J : ℕ} (k : 0 < J) (u : ∀ j ∈ s, j < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ w, representation (insert J s) s.card (ratioRate X) C w := by
  obtain ⟨p,xp⟩ := interpolate s 1
  obtain ⟨q,xq⟩ := interpolate s (node J)
  refine ⟨weightSize s p q,zero_lt_one.trans_le (weight_ge_one _ _ _),?_⟩
  have t := rate_zero.const_mul (weightSize s p q)
  rw [mul_zero] at t
  filter_upwards [rate_small,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with X h l
  exact represent k u h.1 h.2 xp xq l.le


end
end GapTwo.Lift
