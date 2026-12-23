import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring

/-! A logarithmic-time evaluation of the Lucas U test used in the table.
A pair (a,b) represents a+bT, where T² = 1+PT. The coefficient of T in
T^e is U_e(P,-1). Only the proof of that identity uses the slow recursion. -/
namespace TableLucas

def product (P : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1+P*x.2*y.2)

def step (P : ℕ) (x : ℕ × ℕ) := (x.2, x.1+P*x.2)

def power (P : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | e+1 => step P (power P e)

def U (P e : ℕ) := (power P e).2

theorem recurrence (P e : ℕ) : U P (e+2) = U P e + P*U P (e+1) := rfl
theorem initial (P : ℕ) : U P 0 = 0 ∧ U P 1 = 1 := by
  simp [U,power,step]

theorem add (P a b : ℕ) :
    power P (a+b) = product P (power P a) (power P b) := by
  induction b with
  | zero => simp [power,product]
  | succ b ih =>
    rw [← Nat.add_assoc, power, ih, power]
    simp [product,step]
    constructor <;> ring

def red (n : ℕ) (x : ℕ × ℕ) := (x.1%n, x.2%n)

theorem reduce_product (n P : ℕ) (x : ℕ × ℕ) :
    red n (product P (red n x) (red n x)) = red n (product P x x) := by
  simp [red,product,← ZMod.natCast_eq_natCast_iff']

theorem reduce_step (n P : ℕ) (x : ℕ × ℕ) :
    red n (step P (red n x)) = red n (step P x) := by
  simp [red,step,← ZMod.natCast_eq_natCast_iff']

def fast (n P e : ℕ) : ℕ × ℕ :=
  if e = 0 then (1%n,0) else
    let w := fast n P (e/2)
    let u := red n (product P w w)
    if e%2 = 0 then u else red n (step P u)
termination_by e

theorem fast_eq (n P e : ℕ) : fast n P e = red n (power P e) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [fast]
    split
    · rename_i hz
      simp [hz,power,red]
    rename_i hn
    rw [ih (e/2) (by omega)]
    dsimp only
    rw [reduce_product,← add]
    split
    · exact congrArg (fun a => red n (power P a)) (by omega)
    rw [reduce_step,← power]
    exact congrArg (fun a => red n (power P a)) (by omega)

theorem fast_U (n P e : ℕ) : (fast n P e).2 = U P e % n := by rw [fast_eq]; rfl

#print axioms fast_U
end TableLucas
