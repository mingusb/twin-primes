module
public import Centroid

@[expose] public section


namespace Calculator.Cone
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1200000


variable {n k : ℕ}
def plane (g : Fin (n+1) → V k) : V (n+1) :=
  fun i => planar (centre g) (g i)

theorem plane_mean {g : Fin (n+1) → V k} (p : ∀ i j, 0 < g i j) :
    avg (plane g) = value (centre g) := by
  have h (j : Fin k) : (∑ i, g i j / centre g j) = (n:ℝ)+1 := by
    rw [← Finset.sum_div, div_eq_iff (centre_pos p j).ne']
    unfold centre avg
    field_simp
  unfold plane planar avg
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_comm (f:=fun i j => g i j/centre g j)]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem support (g : Fin (n+1) → V k) (x : V n) :
    mix (plane g) x = planar (centre g) (vector g x) := by
  have h : (∑ i, bary x i * ∑ j, g i j / centre g j) =
      ∑ j, vector g x j / centre g j := by
    simp only [vector,mix,Finset.mul_sum,Finset.sum_div,mul_div_assoc]
    exact Finset.sum_comm
  unfold mix plane planar
  simp only [← mul_assoc, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_right_comm (bary x _) (value (centre g))]
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,weights,h]
  ring

theorem lower_integral {g : Fin (n+1) → V k} (p : ∀ i j, 0 < g i j)
    {f : V n → ℝ} (h : IntegrableOn f (base n 1) volume)
    (hf : ∀ x ∈ base n 1, value (vector g x) ≤ f x) :
    value (centre g)/(n.factorial:ℝ) ≤ ∫ x in base n 1, f x := by
  rw [← plane_mean p,← integrate_mix]
  apply setIntegral_mono_on _ h (open_base n 1).measurableSet
  · intro x hx
    rw [support]
    exact (tangency (vector_pos p hx) (centre_pos p)).trans (hf x hx)
  rw [funext (mix_eq (plane g))]
  exact linear_ok _ _ _

#print axioms lower_integral
