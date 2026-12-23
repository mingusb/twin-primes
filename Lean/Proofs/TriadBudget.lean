module
public import TriadCount

@[expose] public section


/-!
The only obstruction to the averaged three-class bound is an extreme
imbalance. In a cover of classes 0 and r, choose r so there are at
most as many differences towards r as towards -r.
-/
namespace PrimeWindows.Gap.Extract.Modular.Triad
set_option maxHeartbeats 1500000

/-- Eliminate the two large bins by adding c copies of the first
inequality to c-b copies of the second. The factor 2403 comes from
the endpoint b=48, c=49, at the tight budget b+c=97. -/
theorem balance {N a u v b c : ℕ}
    (lo : N ≤ 48*(a+u+v)+u) (full : b+c = 97) (b2 : 2 ≤ b) (bc : b < c)
    (left : N ≤ b*a+c*v) (right : N ≤ b*u+c*a) :
    2403*N ≤ 115345*(a+u+v) := by
  suffices (2403:ℤ)*N ≤ 115345*((a:ℤ)+u+v) by exact_mod_cast this
  have e : (b:ℤ)+c = 97 := by exact_mod_cast full
  have y : (N:ℤ) ≤ b*(a:ℤ)+c*(v:ℤ) := by exact_mod_cast left
  have x : (N:ℤ) ≤ b*(u:ℤ)+c*(a:ℤ) := by exact_mod_cast right
  have l : (N:ℤ) ≤ 48*((a:ℤ)+u+v)+u := by exact_mod_cast lo
  let t := (a:ℤ)+u+v
  let j := (b:ℤ)
  let k := (c:ℤ)
  let f := k*k-j*k+j*j
  have bound : (2*k-j)*(N:ℤ) + f*u ≤ k*k*t := by
    have h₁ := mul_le_mul_of_nonneg_left y (show 0 ≤ k by unfold k; positivity)
    have h₂ := mul_le_mul_of_nonneg_left x (show 0 ≤ k-j by unfold k j;omega)
    unfold f t k j at *
    linarith only [h₁,h₂]
  have p : 2 ≤ j := by unfold j;omega
  have q : j ≤ 48 := by unfold j;omega
  have eq : k = 97-j := by unfold j k;omega
  have cap : k*k-48*(2*k-j) ≤ 1 := by
    rw [eq]
    nlinarith
  have cost : 2403 ≤ 2*k-j+f := by
    unfold f
    rw [eq]
    nlinarith [sq_nonneg (48-j)]
  have free : 0 ≤ f := by
    unfold f
    nlinarith [sq_nonneg (k-j),sq_nonneg k,sq_nonneg j]
  by_cases trivial : (N:ℤ) ≤ 48*t
  · change 2403*(N:ℤ) ≤ 115345*t
    linarith [show 0 ≤ t by unfold t; positivity]
  have force := mul_le_mul_of_nonneg_left (show (N:ℤ) ≤ 48*t+u from l) free
  have yes := mul_le_mul_of_nonneg_right cap (show 0 ≤ t by unfold t; positivity)
  have pay := mul_le_mul_of_nonneg_right cost (show 0 ≤ (N:ℤ)-48*t by omega)
  change 2403*(N:ℤ) ≤ 115345*t
  linarith only [force,yes,pay,bound]

theorem budget {N a u v b c : ℕ} (goal : 115345*(a+u+v) < 2403*N)
    (lo : N ≤ 48*(a+u+v)+u) (asc : u ≤ v) (cap : b+c ≤ 97) (nonempty : 1 ≤ b)
    (left : N ≤ b*a+c*v) (right : N ≤ b*u+c*a) :
    b = 1 ∧ 0 < c ∧ c ≤ 96 := by
  have lt : 48*(a+u+v) < N := by omega
  have dense : 49 ≤ c := by
    by_contra! small
    have h : c ≤ 48 := by omega
    rcases le_total a u with low|high
    · have z := Nat.mul_le_mul_right a cap
      have g := Nat.mul_le_mul_right v h
      nlinarith
    · have z := Nat.mul_le_mul_right u cap
      nlinarith
  have one : b = 1 := by
    by_contra! ne
    have f : c ≤ 97-b := by omega
    have y := left.trans (Nat.add_le_add_left (Nat.mul_le_mul_right v f) _)
    have x := right.trans (Nat.add_le_add_left (Nat.mul_le_mul_right a f) _)
    exact goal.not_ge (balance lo (by omega) (by omega) (by omega) y x)
  omega

#print axioms budget
end PrimeWindows.Gap.Extract.Modular.Triad
