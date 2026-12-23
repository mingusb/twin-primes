import GapKnotBridge
import GapLossEnvelope

/-! Each summand used in SY 3.981 is the square of a nonnegative
linear combination of the envelope coefficients. The square root of
its common positive prefactor is absorbed into the combination. -/
namespace PrimeWindows.Gap.Knots
open Finset Classical
noncomputable section


abbrev Slot := Fin lines.length

def dot (x : Slot → ℝ) (f : Line → ℝ) := ∑ i, x i * f (lines.get i)
def sumSq {ι : Type*} (s : Finset ι) (x : ι → Slot → ℝ) (f : Line → ℝ) :=
  ∑ i ∈ s, dot (x i) f ^ 2

theorem energy (x y : ℝ) :
    (0.862783*x + 0.469761*y)^2 ≤ 1.10818732561*x^2 + 0.67222238695*y^2 := by
  have a := mul_nonneg (show (0:ℝ) ≤ 0.862783*0.469761/0.897585 by norm_num)
    (sq_nonneg (0.897585*x-y))
  linarith only [a,sq_nonneg x,sq_nonneg y]

theorem smaller_difference {ι : Type*} {s : Finset ι} {x : ι → Slot → ℝ}
    (v : sumSq s x aV ≤ 0.01392079908) (u : sumSq s x aU ≤ 0.01121541628) :
    sumSq s x jointMax ≤ 0.02296610701 := by
  have h : sumSq s x jointMax ≤ 1.10818732561*sumSq s x aV+0.67222238695*sumSq s x aU := by
    unfold sumSq
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : dot (x i) jointMax = 0.862783*dot (x i) aV + 0.469761*dot (x i) aU := by
      unfold dot jointMax
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl (by intros; ring)
    rw [h]
    exact energy _ _
  linarith only [v,u,h]

def topV (a : Line) := max (0.55*aU a) (0.06102*p0 a*aV a)
def topU (a : Line) := 0.55*aD a+0.02850*p0 a*aU a

theorem tighten {ι : Type*} {s : Finset ι} {x : ι → Slot → ℝ}
    (nx : ∀ i ∈ s, ∀ j, 0 ≤ x i j) {f g : Line → ℝ} {k : ℝ}
    (h : ∀ a ∈ lines, 0 ≤ f a ∧ f a ≤ k*g a) :
    sumSq s x f ≤ k^2*sumSq s x g := by
  unfold sumSq
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←mul_pow]
  have b (j : Slot) := h (lines.get j) (List.get_mem _ _)
  apply pow_le_pow_left₀ (sum_nonneg fun j _ => mul_nonneg (nx i hi j) (b j).1)
  unfold dot
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm k]
  exact mul_le_mul_of_nonneg_left (b j).2 (nx i hi j)

theorem projected_rows {ι : Type*} {s : Finset ι} {x : ι → Slot → ℝ}
    (nx : ∀ i ∈ s, ∀ j, 0 ≤ x i j)
    (v : sumSq s x refV ≤ 0.26317547635) (u : sumSq s x refU ≤ 0.15876768854) :
    sumSq s x topV ≤ 0.13437747217 ∧ sumSq s x topU ≤ 0.08531716730 := by
  have left := tighten nx (f := topV) (g := refV) (k := 0.714563) (by
    intro a ha
    obtain ⟨c,d,_⟩ := knot_values ha
    refine ⟨le_trans ?_ (le_max_left _ _),max_le c d⟩
    unfold aU
    positivity)
  have right := tighten nx (f := topU) (g := refU) (k := 0.733056) (by
    intro a ha
    refine ⟨?_,(knot_values ha).2.2⟩
    unfold topU aD p0 aU
    positivity)
  exact ⟨by linarith only [left,v],by linarith only [right,u]⟩

#print axioms energy
#print axioms smaller_difference
#print axioms tighten
#print axioms projected_rows

end
end PrimeWindows.Gap.Knots
