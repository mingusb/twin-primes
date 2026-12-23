import ScreenUpper

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m n : ℕ} {P η δ A B U : ℝ}

theorem radius_facts (m : ℕ) (p : 0 ≤ P) (u : 0 ≤ η) (b : η ≤ δ) :
    0 ≤ 2*best m P η δ ∧ 2*best m P η δ ≤ P+η ∧
    2*best m P η δ + max 0 (2*best m P η δ - 2*η)/(2*m:ℝ) ≤ 2*δ := by
  have d : 0 ≤ δ := u.trans b
  have g : best m P η δ ≤ (P+η)/2 := min_le_left _ _
  have f : best m P η δ ≤ (η + 2*(m:ℝ)*δ)/(2*m+1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at f
  refine ⟨by unfold best rawRadius;positivity,by linarith only [g],?_⟩
  by_cases j : 2*best m P η δ ≤ 2*η
  · rw [max_eq_left (sub_nonpos.mpr j),zero_div,add_zero]
    linarith only [j,b]
  have a : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => by
    subst m;norm_num at f;linarith only [f,j]))
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge j)),←le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  linarith only [f]

theorem allowed_front (v : 0 < m) (g : 0 ≤ A) (c : A ≤ P+η) (u : 0 ≤ η) :
    fits m P η (front A (P+η-A)) := by
  have h := sub_nonneg.mpr c
  constructor
  · intro i _
    unfold front
    split_ifs <;> positivity
  rw [show_front (by omega),cos_zero,mul_one,abs_le]
  constructor <;> linarith only [u]

theorem allowed_ramp (v : 0 < m) (g : 0 ≤ A) (c : A ≤ P+η) (u : 0 ≤ η) :
    fits m P η (ramp (2*m) (max 0 (A-2*η)) (P+η-A)) := by
  have h := sub_nonneg.mpr c
  constructor
  · intro i w
    have d : 0 ≤ (((2*m:ℕ):ℝ)+1) - i := by
      rw [←Nat.cast_succ]
      exact sub_nonneg.mpr (Nat.cast_le.mpr w.le)
    unfold ramp
    split_ifs <;> positivity
  rw [(sizes (by omega : 0 < 2*m) A _ _).2,abs_le]
  have a : max 0 (A-2*η) ≤ A := max_le g (by linarith)
  constructor <;> linarith only [a,le_max_right (0:ℝ) (A-2*η)]

#print axioms radius_facts
#print axioms allowed_front
#print axioms allowed_ramp
end
end GapTwo.Screen
