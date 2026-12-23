import GapInsertion

/-! The inner profile vanishes wherever the outer price is active.
Project away that profile before using the outer estimate. The residual
on inner rows is nonpositive, regardless of the chosen projection. -/
namespace PrimeWindows.Gap.Projection
open Finset
noncomputable section

def theta : ℝ := 0.587
def slope : ℝ := 0.707

def square (a g u v : ℝ) := (v-u)^2+a*u^2+(g-1)*v^2

theorem complete (a g u v : ℝ) :
    square a g u v = (theta*v-u)^2/theta +
      (a+1-1/theta)*u^2+(g-theta)*v^2 := by
  unfold square theta
  ring

theorem project {a g u v : ℝ} (sep : g = 0 ∨ u = 0) :
    square a g u v ≤ (theta*v-u)^2/theta +
      max 0 (a+1-1/theta)*u^2+max 0 (g-theta)*(v-slope*u)^2 := by
  rw [complete]
  apply add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
  rcases sep with e|e
  · have neg : g-theta ≤ 0 := by rw [e]; norm_num [theta]
    exact (mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg v)).trans
      (mul_nonneg (le_max_left _ _) (sq_nonneg _))
  · rw [e,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

def loss (v u f : ℝ) :=
  1.041293*((theta-1)*v+(1/theta-1)*u+f) +
  0.923859930*u+2.012223464*((1-slope)*v+(slope^2-slope)*u+slope*f)

theorem shift1 (v u : ℝ) :
    (theta*v-u)^2/theta = (theta-1)*v^2 + (1/theta-1)*u^2+(v-u)^2 := by
  unfold theta
  ring

theorem shift2 (v u : ℝ) :
    (v-slope*u)^2 = (1-slope)*v^2+(slope^2-slope)*u^2+slope*(v-u)^2 := by
  ring

theorem envelope {v u f : ℝ} (nv : 0 ≤ v) (nu : 0 ≤ u) (nf : 0 ≤ f) :
    loss v u f ≤ 0.15952747*v+1.23965617*u+2.463935*f := by
  unfold loss theta slope
  linarith only [nv,nu,nf]

theorem assemble {ι : Type*} (s : Finset ι) (w a g eu ev : ι → ℝ) {v u f : ℝ}
    (positive : ∀ i ∈ s, 0 ≤ w i)
    (sep : ∀ i ∈ s, g i = 0 ∨ eu i = 0)
    (common : (∑ i ∈ s, w i*((theta*ev i-eu i)^2/theta)) ≤
      1.041293*((theta-1)*v+(1/theta-1)*u+f))
    (inner : (∑ i ∈ s, w i*(max 0 (a i+1-1/theta)*eu i^2)) ≤ 0.923859930*u)
    (outer : (∑ i ∈ s, w i*(max 0 (g i-theta)*(ev i-slope*eu i)^2)) ≤
      2.012223464*((1-slope)*v+(slope^2-slope)*u+slope*f)) :
    ∑ i ∈ s, w i * square (a i) (g i) (eu i) (ev i) ≤ loss v u f := by
  apply le_trans _ (add_le_add (add_le_add common inner) outer)
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [←mul_add,←mul_add]
  exact mul_le_mul_of_nonneg_left (project (sep i hi)) (positive i hi)

#print axioms complete
#print axioms project
#print axioms shift1
#print axioms shift2
#print axioms envelope
#print axioms assemble

end
end PrimeWindows.Gap.Projection
