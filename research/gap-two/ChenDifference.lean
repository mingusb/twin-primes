import ChenRebate

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

/-- Positive differences. Order j kills all degrees strictly below j. -/
def delta (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, r => f r
  | j+1, r => delta f j r - 2^j * delta f j (r/2)

def factorCost : ℕ → ℝ
  | 0 => 1
  | j+1 => (1+2^j) * factorCost j

def atom (j d : ℕ) (r : ℝ) := Lift.residual j (d+1) * r^d

theorem atomic (X j : ℕ) (r : ℝ) : delta (fun t => Soft.mass t X) j r =
    ∑ p ∈ primes X, atom j (degree p) r := by
  induction j generalizing r with
  | zero => simp [Soft.mass,Tail.total,atom,Lift.residual,degree,delta]
  | succ j ih =>
    rw [delta,ih,ih,Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [atom,atom,atom,Lift.residual,pow_succ (2:ℝ) j,pow_succ (2:ℝ) (degree p),div_pow]
    ring

theorem error (f g : ℝ → ℝ) (j : ℕ) (r ε : ℝ)
    (h : ∀ i : ℕ, i ≤ j → |f (r/2^i) - g (r/2^i)| ≤ ε) :
    |delta f j r - delta g j r| ≤ factorCost j * ε := by
  induction j generalizing r with
  | zero => simpa [delta,factorCost] using h 0 le_rfl
  | succ j ih =>
    have l := ih (r/2) (fun i v => by
      rw [div_div,←pow_succ']
      exact h (i+1) (by omega))
    have u := ih r (fun i v => h i (by omega))
    rw [delta,delta,factorCost,show ∀ a b c d : ℝ, a-2^j*b-(c-2^j*d) =
      (a-c)-2^j*(b-d) by intros;ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^j)]
    linarith only [u,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (2:ℝ)^j)]

theorem atom_pos (j d : ℕ) {r : ℝ} (p : 0 ≤ r) : 0 ≤ atom j d r :=
  mul_nonneg (unit j (Nat.succ_pos d)).1 (pow_nonneg p _)

theorem atom_max (j d : ℕ) {r R : ℝ} (p : 0 < r) (b : r ≤ R) (h : R ≤ 1/2) :
    atom j d r ≤ atom j j R := by
  have a := largest (m:=j) (Nat.succ_pos d) p.le (b.trans h)
  rw [pow_succ,pow_succ,←mul_assoc,←mul_assoc] at a
  exact (le_of_mul_le_mul_right a p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ p.le b _) (unit j (Nat.succ_pos j)).1)

theorem atom_lead (j : ℕ) {r : ℝ} (p : 0 < r) : 0 < atom j j r :=
  mul_pos (lead_pos j) (pow_pos p _)

#print axioms atomic
#print axioms error
#print axioms atom_max
end
end GapTwo.Chen
