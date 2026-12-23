import ShiftSplit
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Heath-Brown's identity, on actual integers with Dirichlet convolution.
Here zeta is the constant-one arithmetic function on positive inputs and
the unit is the point mass at 1. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section
open scoped ArithmeticFunction
open scoped ArithmeticFunction.zeta

abbrev AF := ArithmeticFunction ℝ

def cutMob (w : ℕ) : AF :=
  ⟨fun n => if n ≤ w then (ArithmeticFunction.moebius : AF) n else 0, by simp⟩

def deltaMob (w : ℕ) : AF := 1 - cutMob w * ζ

theorem zero_small {w n : ℕ} (h : n ≤ w) : deltaMob w n = 0 := by
  have e : (cutMob w * ζ : AF) n = ((ArithmeticFunction.moebius : AF) * ζ) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.coe_mul_zeta_apply]
    refine sum_congr rfl fun d hd => ?_
    have a := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans h
    simp [cutMob,a]
  change (1 : AF) n - (cutMob w * ζ : AF) n = 0
  rw [e,ArithmeticFunction.coe_moebius_mul_coe_zeta,sub_self]

theorem below_product {f g : AF} {a b n : ℕ}
    (l : ∀ i, i < a → f i = 0) (r : ∀ i, i < b → g i = 0)
    (h : n < a*b) : (f*g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun z hz => ?_
  by_cases u : z.1 < a
  · rw [l _ u,zero_mul]
  have v : z.2 < b := by
    by_contra! k
    exact h.not_ge ((Nat.mul_le_mul (le_of_not_gt u) k).trans_eq
      (Nat.mem_divisorsAntidiagonal.mp hz).1)
  rw [r _ v,mul_zero]

theorem zero_pow (w k n : ℕ) (h : n < (w+1)^k) : (deltaMob w ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h ⊢
    simp [show n = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at h ⊢
    exact below_product ih (fun _ p => zero_small (Nat.le_of_lt_succ p)) h

def fourSum (u : AF) : AF :=
  (4*u - 6*u^2*ζ + 4*u^3*(ζ:AF)^2 - u^4*(ζ:AF)^3) * ArithmeticFunction.log

theorem fourIdentity (u : AF) :
    Λ = fourSum u + (1-u*ζ)^4 * Λ := by
  unfold fourSum
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  ring

theorem heath_brown {w n : ℕ} (h : n < (w+1)^4) :
    Λ n = fourSum (cutMob w) n := by
  have r : (deltaMob w ^ 4 * Λ) n = 0 := by
    refine below_product (zero_pow w 4) (b:=1) ?_ (by simpa using h)
    intro i hi
    simp [show i = 0 by omega]
  calc
    Λ n = (fourSum (cutMob w) + deltaMob w ^ 4 * Λ) n :=
      congrArg (fun f : AF => f n) (fourIdentity (cutMob w))
    _ = _ := by
      change fourSum (cutMob w) n + (deltaMob w ^ 4 * Λ) n = _
      rw [r,add_zero]

#print axioms heath_brown


end
end PrimeWindows.FixedShift
