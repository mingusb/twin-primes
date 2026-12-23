module
public import WheelShift

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def D : ℝ := 8/35
def A : ℝ := log 2 + log 3/2 + log 5/4 + log 7/6
def res (s : Finset ℕ) (x : ℝ) := H s x - D*(∏ p ∈ s, atom p)*(A - log x)
def ticket (s : Finset ℕ) (x : ℝ) (n : ℕ) := |res s ((n:ℝ)^2*x)| / (n:ℝ)^2
def surcharge (p : ℕ) := 1 + 2*c p*(√p+1)
def cleanSet (s t : Finset ℕ) :=
  ∀ n ∈ t, n.Coprime 210 ∧ ∀ p ∈ s, ¬p ∣ n
def envelope (s : Finset ℕ) (a : ℝ) :=
  ∀ x : ℝ, 0 < x → ∀ t : Finset ℕ, cleanSet s t → (∑ n ∈ t, ticket s x n) ≤ a * √x

theorem cp {p : ℕ} (hp : good p) : 0 < c p := by
  have h7 : 7 < (p:ℝ) := by exact_mod_cast hp.1
  have h : 0 < (p:ℝ)-2 := by linarith
  unfold c
  positivity

theorem next_res {s : Finset ℕ} (hs : ok s) {p : ℕ} (hp : good p) (out : p ∉ s)
    {x : ℝ} (hx : 0 < x) :
    res (insert p s) x = res s x + c p * (2 * res s (p*x) - res s ((p:ℝ)^2*x)) := by
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp.2.pos
  have atp : atom p = 1+c p := by unfold atom; rw [ite_eq_left (show 7 < p ∧ Nat.Prime p from hp)]; rfl
  unfold res
  rw [advance hs hp out hx, prod_insert out, atp, Real.log_mul p0.ne' hx.ne',
    Real.log_mul (pow_pos p0 2).ne' hx.ne',Real.log_pow]
  push_cast
  ring

theorem triangle (a b d k : ℝ) (hk : 0 ≤ k) :
    |a + k * (2*b-d)| ≤ |a| + k * (2*|b|+|d|) := by
  have h := abs_add_le a (k*(2*b-d))
  rw [abs_mul,abs_of_nonneg hk] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hk))
  simpa [abs_mul] using abs_sub (2*b) d

theorem split_charge {s : Finset ℕ} (hs : ok s) {p : ℕ} (hp : good p) (out : p ∉ s)
    {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    ticket (insert p s) x n ≤
      (ticket s x n + ticket s x (p*n)) +
      (2*c p*ticket s ((p:ℝ)*x) n + 2*c p/p*ticket s ((p:ℝ)^2*x) n) := by
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp.2.pos
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have red : c p = 1/(p:ℝ)^2 + 2*c p/p := by
    have h7 : 7 < (p:ℝ) := by exact_mod_cast hp.1
    have h : 0 < (p:ℝ)-2 := by linarith
    unfold c
    field_simp
    ring
  unfold ticket
  rw [next_res hs hp out (show 0 < (n:ℝ)^2*x by positivity)]
  refine (div_le_div_of_nonneg_right (triangle _ _ _ _ (cp hp).le) (sq_nonneg (n:ℝ))).trans ?_
  rw [Nat.cast_mul, mul_pow, mul_assoc ((p:ℝ)^2),
    show (n:ℝ)^2*((p:ℝ)*x) = p*((n:ℝ)^2*x) from by ring,
    show (n:ℝ)^2*((p:ℝ)^2*x) = (p:ℝ)^2*((n:ℝ)^2*x) from by ring]
  rw [mul_add (c p)]
  nth_rw 2 [red]
  exact le_of_eq (by field_simp; ring)

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
