module
public import StepChecks

@[expose] public section


namespace Calculator.SieveWindow
open Real Set MeasureTheory
noncomputable section


def edge (i : ℝ) := (2112-i)/3840
def density (h : ℝ → ℝ) (t : ℝ) := 2*h (12*(11/20-t))/(t*(11/20-t))

/-- The cutoff rule of (5.1), only for the 127 rows actually used. -/
def accepts (h : ℝ → ℝ) (rows : List (ℚ × ℚ)) (i : ℚ) : Prop :=
  match rows with
  | [] => True
  | (r,_)::rs =>
    (∀ x : ℝ, 1 ≤ x → x ≤ (i:ℝ)/320 → cost ((i:ℝ)/320) ((r:ℝ)/1000) ≤ h x) ∧
      accepts h rs (i-1)

theorem part {h : ℝ → ℝ}
    (fint : IntervalIntegrable (density h) volume (29/100) (1/3))
    {a b : ℝ} (h₁ : 29/100 ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ 1/3) :
    IntervalIntegrable (density h) volume a b := by
  apply fint.mono_set
  rw [uIcc_of_le h₂, uIcc_of_le (by norm_num : (29:ℝ)/100 ≤ 1/3)]
  exact Icc_subset_Icc h₁ h₃

theorem one_cell {h : ℝ → ℝ}
    (fint : IntervalIntegrable (density h) volume (29/100) (1/3))
    {i r b : ℚ} (hg : good i r b)
    (hc : ∀ x : ℝ, 1 ≤ x → x ≤ (i:ℝ)/320 → cost ((i:ℝ)/320) ((r:ℝ)/1000) ≤ h x) :
    ((7680*(b/10^8)/(i*(2112-i)) : ℚ) : ℝ) ≤
      ∫ t in edge i..edge ((i:ℝ)-1), density h t := by
  obtain ⟨h₁,h₂,h₃,hr,hb⟩ := hg
  have h₄ : (833:ℝ) ≤ i := by exact_mod_cast h₁
  have h₅ : (i:ℝ) ≤ 959 := by exact_mod_cast h₂
  have h₆ : 0 ≤ (b:ℝ) := by exact_mod_cast h₃
  have h₇ := price 4 hr
  have h₈ := ((Rat.cast_le (K:=ℝ)).mpr hb).trans h₇
  push_cast at h₈ ⊢
  let a := edge i
  have ha : 29/100 ≤ edge i := by unfold edge; linarith
  have he : edge i ≤ edge ((i:ℝ)-1) := by unfold edge; linarith
  have hf : edge ((i:ℝ)-1) ≤ 1/3 := by unfold edge; linarith
  let c : ℝ := 2*((b:ℝ)/10^8)/(a*(11/20-a))
  have pa : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have pi : 0 < (i:ℝ) := by linarith
  have wi : 0 < 2112-(i:ℝ) := by linarith
  have area : 7680*((b:ℝ)/10^8)/((i:ℝ)*(2112-i)) =
      ∫ _ in edge i..edge ((i:ℝ)-1), c := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    have ae : a*(11/20-a) = ((i:ℝ)*(2112-i))/3840^2 := by unfold a edge; ring
    unfold c
    rw [ae]
    field_simp
    unfold edge
    ring
  rw [area]
  apply intervalIntegral.integral_mono_on he intervalIntegrable_const (part fint ha he hf)
  intro t ht
  have pt : 0 < t := pa.trans_le ht.1
  have qt : 0 < 11/20-t := by linarith [ht.2]
  have tt : t*(11/20-t) ≤ a*(11/20-a) := by
    have t₁ : a ≤ t := ht.1
    have t₂ : 29/100 ≤ a := ha
    nlinarith
  have hl : 1 ≤ 12*(11/20-t) := by linarith [ht.2]
  have hh : 12*(11/20-t) ≤ (i:ℝ)/320 := by
    have x := ht.1
    unfold edge at x
    linarith
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*((b:ℝ)/10^8))
    (mul_pos pt qt) tt).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h₈.trans (hc _ hl hh)) (by norm_num)) (mul_pos pt qt).le)
