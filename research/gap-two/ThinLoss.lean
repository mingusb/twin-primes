import ThinCount

namespace GapTwo.Thin
open Strip Filter Real Finset Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def lost (j : ℕ) (D : ℕ → ℝ) (X : ℕ) :=
  Soft.normal X (((Soft.twins X).card:ℝ) - Tail.total (Moving.penalty j (D X)) X)

theorem loss_eq (j : ℕ) (D : ℕ → ℝ) (X : ℕ) :
    lost j D X = Soft.normal X (((Miss.band X j).card:ℝ) / D X) := by
  have h : Tail.total (Moving.penalty j (D X)) X =
      ((Soft.twins X).card:ℝ) - (Miss.band X j).card / D X := by
    rw [Tail.total,Soft.twins,Miss.band,←sum_boole,←sum_boole,sum_div,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    simp only [←cardFactors_eq_one_iff_prime]
    unfold Moving.penalty
    generalize cardFactors (p+2) = k
    by_cases a : k = 1
    · subst k
      simp [show ¬ j+2 ≤ 1 by omega]
    simp only [if_neg a]
    split <;> simp
  rw [lost,h,sub_sub_cancel]

theorem loss_upper (j : ℕ) {e : ℝ} (h : 0 < e) (u : e ≤ 1/8)
    (k : e * ((j:ℝ)+5) ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ → ℝ, 0 < D X →
    lost j D X ≤ (budget e * (2*c₂)) * ((Drift.scale X)^(j+4) / D X) := by
  have f : e * ((↑(j+5:ℕ)):ℝ) ≤ 1 := by push_cast;exact k
  filter_upwards [limited h u f,eventually_gt_atTop 1] with X l x
  intro D a
  have b : Miss.band X j ⊆ Tail.few X (j+5) := fun _ m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.2⟩
  have g := (Nat.cast_le.mpr (card_le_card b)).trans l
  have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have y := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  rw [loss_eq,Soft.normal]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right g a.le) (sq_nonneg _)) p.le).trans_eq ?_
  rw [forecast,show j+5-1 = j+4 by omega]
  field_simp

theorem small (j : ℕ) {D : ℕ → ℝ} (d : ∀ᶠ X : ℕ in atTop, 0 < D X)
    (v : Tendsto (fun X => (Drift.scale X)^(j+4) / D X) atTop (𝓝 0)) :
    Tendsto (lost j D) atTop (𝓝 0) := by
  let e := 1 / ((j:ℝ)+8)
  have a : 0 < e := by unfold e;positivity
  have b : e ≤ 1/8 := by unfold e;gcongr;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have c : e * ((j:ℝ)+5) ≤ 1 := by
    unfold e
    field_simp
    linarith
  have g := v.const_mul (budget e * (2*c₂))
  rw [mul_zero] at g
  apply squeeze_zero' _ _ g
  · filter_upwards [d] with X p
    rw [loss_eq,Soft.normal]
    positivity
  filter_upwards [d,loss_upper j a b c] with X p h
  exact h D p

theorem power (j : ℕ) {n : ℕ} (h : j+4 < n) :
    Tendsto (lost j (fun X => (Drift.scale X)^n)) atTop (𝓝 0) := by
  have p := Drift.scale_limit.eventually (eventually_gt_atTop 0)
  apply small j
  · filter_upwards [p] with X u
    exact pow_pos u _
  have f : Tendsto (fun X => (Drift.scale X)^(n-(j+4))) atTop atTop :=
    (tendsto_pow_atTop (by omega : n-(j+4) ≠ 0)).comp Drift.scale_limit
  apply f.inv_tendsto_atTop.congr'
  filter_upwards [p] with X x
  rw [Pi.inv_apply,pow_sub₀ _ x.ne' h.le,←div_eq_mul_inv,inv_div]

theorem sixth : Tendsto (lost 1 (fun X => (Drift.scale X)^6)) atTop (𝓝 0) :=
  power _ (by decide)

#print axioms small
#print axioms power
#print axioms sixth
end
end GapTwo.Thin
