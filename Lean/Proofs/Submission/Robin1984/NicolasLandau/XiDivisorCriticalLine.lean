module
public import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannXiDivisorZeros

@[expose] public section


/-!
## Provenance

- Classification: **Standard mathematical formalization**.
- Mathematical source: A conventional algebraic, analytic, order-theoretic, or finite-sum fact with no single author claimed.
- Formalization note: The fact is standard; its exact statement, chosen constants, and Lean proof are formalization work.
- PROVENANCE-END
-/

/-!
# Multiplicity-aware xi zeros on the critical line

The xi divisor index records every zero with its analytic multiplicity.  This
module converts each indexed xi zero to a nontrivial zeta zero and applies RH.
-/

namespace Robin1984

noncomputable section

open Complex

/-- Away from zero and one, a zero of xi is a zero of completed zeta. -/
theorem completedRiemannZeta_eq_zero_of_riemannXi_eq_zero
    {z : Complex} (hzZero : Not (z = 0)) (hzOne : Not (z = 1))
    (hXi : riemannXi z = 0) :
    completedRiemannZeta z = 0 := by
  rw [riemannXi_eq_mul_completedRiemannZeta hzZero hzOne] at hXi
  have hNumerator :
      z * (z - 1) * completedRiemannZeta z = 0 :=
    (div_eq_zero_iff.mp hXi).resolve_right (by norm_num)
  rcases mul_eq_zero.mp hNumerator with hFactor | hCompleted
  . rcases mul_eq_zero.mp hFactor with hz | hzSub
    . exact (hzZero hz).elim
    . exact (hzOne (sub_eq_zero.mp hzSub)).elim
  . exact hCompleted

/-- Away from zero and one, a zero of xi is a zero of zeta. -/
theorem riemannZeta_eq_zero_of_riemannXi_eq_zero
    {z : Complex} (hzZero : Not (z = 0)) (hzOne : Not (z = 1))
    (hXi : riemannXi z = 0) :
    riemannZeta z = 0 := by
  have hCompleted :
      completedRiemannZeta z = 0 :=
    completedRiemannZeta_eq_zero_of_riemannXi_eq_zero
      hzZero hzOne hXi
  rw [riemannZeta_def_of_ne_zero hzZero, hCompleted, zero_div]


end

end Robin1984
