module
public import GapSumGrid

@[expose] public section


/-! A finite ratio test for nonnegative polynomials. Reweighting the
monomials by increasing the variable shifts mass to the right. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section

open Finset Knots

def evalSix (a : Fin 6 → ℕ) (x : ℝ) : ℝ := ∑ i, (a i:ℝ)*x^i.val

def orderedPair (n d : Fin 6 → ℕ) : Prop :=
  ∀ i j : Fin 6, i ≤ j → n j * d i ≤ n i * d j

theorem opposite {n d : Fin 6 → ℕ} (h : orderedPair n d)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    evalSix n y * evalSix d x ≤ evalSix n x * evalSix d y := by
  let k (u v : ℝ) (i j : Fin 6) := ((n i:ℝ)*u^i.val)*((d j:ℝ)*v^j.val)
  have line (i j : Fin 6) (s : i ≤ j) :
      k y x i j + k y x j i ≤ k x y i j + k x y j i := by
    have w : (n j:ℝ)*d i ≤ (n i:ℝ)*d j := by exact_mod_cast h i j s
    have r : y^i.val*x^j.val ≤ x^i.val*y^j.val := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val from s)
      rw [ha,pow_add,pow_add]
      have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy a)
        (mul_nonneg (pow_nonneg hx i.val) (pow_nonneg (hx.trans hy) i.val))
      linarith only [b]
    unfold k
    linarith only [mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr r)]
  have sw (i j : Fin 6) : k y x i j + k y x j i ≤ k x y i j + k x y j i := by
    rcases le_total i j with e|e
    · exact line i j e
    rw [add_comm,add_comm (k x y i j)]
    exact line j i e
  have sym (u v : ℝ) :
      ∑ i, ∑ j, (k u v i j + k u v j i) = 2*(evalSix n u * evalSix d v) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => k u v j i),two_mul]
    unfold k evalSix
    simp only [←mul_sum,←sum_mul]
  have b := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => sw i j
  rw [sym,sym] at b
  linarith only [b]

#print axioms opposite

end
end PrimeWindows.Gap.Renewal
