module
public import CancelIntegral
public import FanChoice

@[expose] public section


namespace Calculator.Added
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open Set
noncomputable section
set_option maxHeartbeats 2000000

open PrimeWindows.Gap.Renewal Real

theorem member {x : V 5} (h : x ∈ domain) :
    ∃ i, i ∈ labels ∧ x ∈ lot i.1 i.2 := by
  obtain ⟨i,q⟩ := Set.mem_iUnion.mp h
  obtain ⟨g,p⟩ := Set.mem_iUnion.mp q
  exact ⟨i,g,p⟩

theorem separate_old : Disjoint domain Fan.domain := by
  apply Set.disjoint_left.mpr
  intro x a b
  obtain ⟨i,hi,hp⟩ := member a
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp b
  have w := (parse hp).1
  have u := (Fan.parse hj).1
  have e := w.edge
  have z := w.sign
  have y := u.j
  have t := w.d
  have v := u.h
  by_cases p : i.1 = 5
  · rw [p] at z
    norm_num at z
    split at y <;> linarith
  · simp [p] at e
    linarith

theorem level_lt {x : V 5} (h : x ∈ domain) (δ : ℝ) :
    level δ (x 3) (x 2) (x 1) < threshold x := by
  obtain ⟨⟨t,i⟩,hi,p⟩ := member h
  change x ∈ lot t i at p
  simp [labels] at hi
  have lim : i < 3 := by omega
  obtain ⟨m,q⟩ := parse p
  obtain ⟨a,b,c,d,e,f,g,h,j,k⟩ := m
  interval_cases i <;> simp [Fan.cut] at q
  · apply low (x:=x) <;> first | linarith only [a,b,c,d,e,q] | (apply Fan.down; linarith only [a,b,c,d,e,q]) | (apply Fan.up; linarith only [a,b,c,d,e,q])
  · apply low (x:=x) <;> first | linarith only [a,b,c,d,e,q] | (apply Fan.down; linarith only [a,b,c,d,e,q]) | (apply Fan.up; linarith only [a,b,c,d,e,q])
  · simp only [level,one_div,q.1,ite_true]
    exact down q.2

theorem branch {x : V 5} (h : x ∈ domain) (δ : ℝ) (p : well δ x) :
    aperture δ x/x 0 ∈ Icc (1:ℝ) 3 := by
  have k := level_lt h δ
  obtain ⟨i,_,q⟩ := member h
  obtain ⟨a,b,c,d,-,-,-,-,-,-⟩ := (parse q).1
  have r : 0 < x 0 := by linarith
  have z := p.2.2.2
  rw [mem_Icc,le_div_iff₀ r,div_le_iff₀ r]
  unfold aperture
  unfold threshold Fan.part at *
  constructor <;> linarith

theorem cofactor {x : V 5} (h : x ∈ domain) :
    0 < x 1 ∧ 0 ≤ rough x ∧ rough x ≤ 0.567144 := by
  obtain ⟨i,_,q⟩ := member h
  obtain ⟨a,b,c,d,-,-,g,-,-,-⟩ := (parse q).1
  have r : 0 < x 1 := by linarith
  refine ⟨r, Buchstab.nonneg _ _,wu ?_⟩
  rw [le_div_iff₀ r]
  unfold Fan.part
  linarith

theorem choice {x : V 5} (h : x ∈ domain) (δ : ℝ) {g : ℝ} (hg : g ≤ 3.26566)
    {F : ℝ → ℝ} (hF : ∀ z ∈ Icc (1:ℝ) 3, F z = 2/z) :
    best δ x F (switch g x) = switch g x := by
  unfold best
  split
  · rename_i p
    have hz := (parse (member h).choose_spec.2).1.a
    have a : 0 < x 0 := by linarith
    have b : 0 < aperture δ x := by
      have r := (le_div_iff₀ a).mp (branch h δ p).1
      linarith
    rw [hF _ (branch h δ p),show 2/(aperture δ x/x 0)/x 0 = 2/aperture δ x by field_simp]
    obtain ⟨c,j,k⟩ := cofactor h
    have t := level_lt h δ
    unfold threshold at t
    have m := mul_le_mul hg k j (by norm_num)
    apply min_eq_right
    rw [Fan.switch,div_le_div_iff₀ c b]
    have u := mul_le_mul_of_nonneg_right m b.le
    unfold aperture at *
    linarith only [c,u,t]
  · rfl


