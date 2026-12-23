import GapKnotTable

/-! The row multipliers on the two projected profiles. The first
comparison uses the disjoint supports of the inner profile and the
outer charge. The second integrates the difference as one function. -/
namespace PrimeWindows.Gap.Knots
open Finset Classical
noncomputable section


def aV (a : Line) : ℝ := a.v/10^15
def aU (a : Line) : ℝ := a.u/10^15
def aD (a : Line) : ℝ := a.d/10^15
def p0 (a : Line) : ℝ := start a/10^30
def refV (a : Line) := 0.55*aU a+1.84*aV a
def refU (a : Line) := 0.55*aV a+1.41*aU a

theorem knot_values {a : Line} (ha : a ∈ lines) :
    0.55*aU a ≤ 0.714563*refV a ∧
    0.06102*p0 a*aV a ≤ 0.714563*refV a ∧
    0.55*aD a+0.02850*p0 a*aU a ≤ 0.733056*refU a := by
  have g := checked (List.all_eq_true.mp all_ok _ ha)
  obtain ⟨r,s,t⟩ := g.1
  have R : (10:ℝ)^6*55*a.u ≤ 714563*(55*(a.u:ℝ)+184*a.v) := by exact_mod_cast r
  have S : (6102000:ℝ)*start a*a.v ≤ 714563*(55*(a.u:ℝ)+184*a.v)*10^30 := by
    exact_mod_cast s
  have T : (10:ℝ)^6*55*a.d*10^30 + 2850000*start a*a.u ≤
      733056*(55*(a.v:ℝ)+141*a.u)*10^30 := by exact_mod_cast t
  unfold refV refU aV aU aD p0
  exact ⟨by linarith only [R],by linarith only [S],by linarith only [T]⟩

theorem projected {a : Line} (ha : a ∈ lines) {u g d i : ℝ}
    (sep : g = 0 ∨ u = 0) (hu : |u| ≤ 0.55*aU a)
    (hg : |g| ≤ 0.06102*p0 a*aV a) (hd : |d| ≤ 0.55*aD a)
    (hi : |i| ≤ 0.02850*p0 a*aU a) :
    |u-g| ≤ 0.714563*refV a ∧ |d-i| ≤ 0.733056*refU a := by
  obtain ⟨a₁,a₂,a₃⟩ := knot_values ha
  refine ⟨?_,(abs_sub _ _).trans ((add_le_add hd hi).trans a₃)⟩
  rcases sep with h|h
  · rw [h,sub_zero]
    exact hu.trans a₁
  · rw [h,zero_sub,abs_neg]
    exact hg.trans a₂

def diff (z : ℤ × ℤ) : ℝ := ((z.1:ℝ)-z.2)/10^15
def jointMax (a : Line) := 0.862783*aV a + 0.469761*aU a

theorem joint_value {a : Line} (ha : a ∈ lines) {z : ℤ × ℤ} (hz : z ∈ a.knots.drop 78) :
    |diff z| ≤ jointMax a := by
  have k := (checked (List.all_eq_true.mp all_ok _ ha)).2.2 _ hz
  have h : (10:ℝ)^6*↑(z.1-z.2).natAbs ≤ 862783*(a.v:ℝ)+469761*(a.u:ℝ) := by
    exact_mod_cast k
  simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at h
  unfold diff jointMax aV aU
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^15)]
  linarith only [h]

theorem global_value {a : Line} (ha : a ∈ lines) {z : ℤ × ℤ} (hz : z ∈ a.knots) :
    |diff z| ≤ aD a := by
  have k := (checked (List.all_eq_true.mp all_ok _ ha)).2.1 _ hz
  have h : (↑(z.1-z.2).natAbs:ℝ) ≤ a.d := by exact_mod_cast k
  simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at h
  unfold diff aD
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^15)]
  linarith only [h]

theorem joint_cell {a : Line} (ha : a ∈ lines) {x y : ℤ × ℤ}
    (hx : x ∈ a.knots.drop 78) (hy : y ∈ a.knots.drop 78) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) : |(1-t)*diff x+t*diff y| ≤ jointMax a :=
  lerp ht ht' (joint_value ha hx) (joint_value ha hy)

#print axioms knot_values
#print axioms projected
#print axioms joint_cell

end
end PrimeWindows.Gap.Knots
