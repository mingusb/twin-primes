import StepSum

namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


def best : ℚ → List (ℚ × ℚ) → ℝ → ℝ
  | _, [], _ => 0
  | i, (r,_)::rs, x =>
    max (if x ∈ Icc (1:ℝ) (i/320) then cost (i/320) (r/1000) else 0) (best (i-1) rs x)

theorem eligible {i : ℚ} {rs : List (ℚ × ℚ)} (h : covered i rs = true)
    {x : ℝ} (hp : 0 < best i rs x) :
    ∃ s r : ℚ, legal s r ∧ x ∈ Icc (1:ℝ) s ∧ best i rs x = cost s r := by
  induction rs generalizing i with
  | nil => simp [best] at hp
  | cons z rs ih =>
    obtain ⟨r,b⟩ := z
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [best] at hp ⊢
    rcases le_total (if x ∈ Icc (1:ℝ) (i/320) then cost (i/320) (r/1000) else 0)
        (best (i-1) rs x) with hl|hl
    · rw [max_eq_right hl] at hp ⊢
      exact ih h.2 hp
    rw [max_eq_left hl] at hp ⊢
    split_ifs at hp ⊢ with hx
    · exact ⟨i/320,r/1000,h.1.2.2.2.1,by push_cast; exact hx,by push_cast; rfl⟩
    · exact False.elim ((lt_irrefl _) hp)

theorem accepts_of {i : ℚ} {rs : List (ℚ × ℚ)} {h : ℝ → ℝ}
    (hh : ∀ x, best i rs x ≤ h x) : accepts h rs i := by
  induction rs generalizing i with
  | nil => trivial
  | cons z rs ih =>
    obtain ⟨r,b⟩ := z
    rw [accepts]
    constructor
    · intro x a b'
      refine le_trans ?_ (hh x)
      rw [best, ite_eq_left (show x ∈ Icc (1:ℝ) ((i:ℝ)/320) from ⟨a,b'⟩)]
      exact le_max_left _ _
    apply ih
    intro x
    refine le_trans ?_ (hh x)
    rw [best]
    exact le_max_right _ _

theorem details (i : ℚ) (rs : List (ℚ × ℚ)) :
    Measurable (best i rs) ∧ (∀ x, 0 ≤ best i rs x) ∧ ∃ c : ℝ, ∀ x, best i rs x ≤ c := by
  induction rs generalizing i with
  | nil =>
    exact ⟨measurable_const,fun _ => le_rfl,0,fun _ => le_rfl⟩
  | cons z rs ih =>
    obtain ⟨r,b⟩ := z
    obtain ⟨m,p,c,bnd⟩ := ih (i-1)
    refine ⟨?_,fun x => ?_,max (cost (i/320) (r/1000)) c,fun x => ?_⟩
    · change Measurable (fun x => max (if x ∈ Icc (1:ℝ) ((i:ℝ)/320) then
        cost (i/320) (r/1000) else 0) (best (i-1) rs x))
      exact (Measurable.ite measurableSet_Icc measurable_const measurable_const).max m
    · rw [best]
      exact (p x).trans (le_max_right _ _)
    rw [best]
    apply max_le _ ((bnd x).trans (le_max_right _ _))
    split
    · exact le_max_left _ _
    · exact ((p x).trans (bnd x)).trans (le_max_right _ _)

def H := best 959 table
def saving10 := ∫ t in (29:ℝ)/100..1/3, density H t

theorem gain : 0.0039684926 < saving10 := by
  obtain ⟨m,p,c,bnd⟩ := details 959 table
  change Measurable H at m
  change ∀ x, H x ≤ c at bnd
  change ∀ x, 0 ≤ H x at p
  have cp := (p 0).trans (bnd 0)
  apply saving _ p (accepts_of fun _ => le_rfl)
  refine IntervalIntegrable.mono_fun' (f:=density H) (g:=fun _ => 50*c)
    intervalIntegrable_const (Measurable.aestronglyMeasurable ?_) ?_
  · unfold density
    fun_prop
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_uIoc (a:=(29:ℝ)/100) (b:=1/3))]
    with t ht
  rw [uIoc_of_le (by norm_num : (29:ℝ)/100 ≤ 1/3)] at ht
  have dl : 1/20 ≤ t*(11/20-t) := by
    have h₁ : 29/100 ≤ t := ht.1.le
    have h₂ : 1/5 ≤ 11/20-t := by linarith [ht.2]
    nlinarith
  have dp : 0 < t*(11/20-t) := by linarith
  rw [Real.norm_eq_abs, density, abs_of_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (p _)) dp.le),div_le_iff₀ dp]
  nlinarith only [bnd (12*(11/20-t)),mul_le_mul_of_nonneg_left dl cp, cp]

#print axioms gain
