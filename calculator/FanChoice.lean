import SieveGamma
import FanDensity
import FanLevel

namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


open PrimeWindows.Gap.Renewal PrimeWindows.Benchmark.SieveDigits Set Real

def aperture (δ : ℝ) (x : V 5) := level δ (x 3) (x 2) (x 1) - part x
def well (δ : ℝ) (x : V 5) :=
  let D := level δ (x 3) (x 2) (x 1)
  2*x 3 < D ∧ x 3+2*x 2 < D ∧ x 3+x 2+2*x 1 < D ∧
    x 3+x 2+x 1+2*x 0 < D
open scoped Classical in
def best (δ : ℝ) (x : V 5) (F : ℝ → ℝ) (w : ℝ) :=
  if well δ x then min (F (aperture δ x/x 0)/x 0) w else w

def rough (x : V 5) := Buchstab.density ((1-part x)/x 1)
def switch (g : ℝ) (x : V 5) := g * rough x / x 1
theorem scale_cap {G : ℝ} (h : G ≤ 5.81637) :
    G / exp eulerMascheroniConstant < 3.26566 := by
  rw [div_lt_iff₀ (exp_pos _)]
  linarith only [h,exp_floor]

theorem branch {x : V 5} (h : x ∈ domain) (δ : ℝ) (p : well δ x) :
    aperture δ x/x 0 ∈ Icc (1:ℝ) 3 := by
  have k := level_lt h δ
  obtain ⟨i,q⟩ := mem_iUnion.mp h
  obtain ⟨a,b,c,d,-,-,-,-,-,-⟩ := (parse q).1
  have r : 0 < x 0 := by linarith
  have z := p.2.2.2
  rw [mem_Icc,le_div_iff₀ r,div_le_iff₀ r]
  unfold aperture
  unfold threshold part at *
  constructor <;> linarith

theorem cofactor {x : V 5} (h : x ∈ domain) :
    0 < x 1 ∧ 0 ≤ rough x ∧ rough x ≤ 0.567144 := by
  obtain ⟨i,q⟩ := mem_iUnion.mp h
  obtain ⟨a,b,c,d,-,-,g,-,-,-⟩ := (parse q).1
  have r : 0 < x 1 := by linarith
  refine ⟨r, Buchstab.nonneg _ _,wu ?_⟩
  rw [le_div_iff₀ r]
  unfold part
  linarith

theorem choice {x : V 5} (h : x ∈ domain) (δ : ℝ) {g : ℝ} (hg : g ≤ 3.26566)
    {F : ℝ → ℝ} (hF : ∀ z ∈ Icc (1:ℝ) 3, F z = 2/z) :
    best δ x F (switch g x) = switch g x := by
  unfold best
  split
  · rename_i p
    have hz := (parse (Set.mem_iUnion.mp h).choose_spec).1.a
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
    rw [switch,div_le_div_iff₀ c b]
    have u := mul_le_mul_of_nonneg_right m b.le
    unfold aperture at *
    linarith only [c,u,t]
  · rfl

#print axioms choice
