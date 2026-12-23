module
public import BranchLoss

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows.Triple
def hit (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

theorem hits (n : ℕ) : Good (hit n) := by
  intro p
  unfold hit
  split <;> norm_num

structure Valid (n : ℕ) (t : Tree) : Prop where
  once : t.all.Nodup
  test : ∀ p ∈ t.all, Nat.Prime p ∧ 2 < p ∧ p < n

def Raw (x n : ℕ) := 1/12 ≤ size x (n+2).minFac

theorem inv (n : ℕ) (hn : Nat.Prime n) (s : List ℕ)
    (h : ∀ p ∈ s, Nat.Prime p ∧ 2 < p ∧ p < n) :
    live (hit n) s = 1 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have k := h p (by simp)
    have a : ¬ p ∣ n := fun t => k.2.2.ne ((Nat.prime_dvd_prime_iff_eq k.1 hn).mp t)
    have b := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp [live,b,hit,a]

theorem dominate {t : Tree} {n : ℕ} (a : Valid n t) :
    primeTest n ≤ t.net (hit n) := by
  unfold primeTest
  split
  · rename_i u
    exact (inv n u t.all a.test).symm.le.trans (t.high (hits _))
  · exact t.nn (hits _)

theorem large {x n : ℕ} (h : 1 < x) (a : Raw x n) :
    x ≤ (n+2).minFac^12 := by
  have p : 1 < (x:ℝ) := by exact_mod_cast h
  have b : 1 < (n+2).minFac := Nat.minFac_prime (by omega : n+2 ≠ 1) |>.one_lt
  have q : (0:ℝ) < (n+2).minFac := by exact_mod_cast (by omega : 0 < (n+2).minFac)
  have u := (le_div_iff₀ (log_pos p)).mp a
  suffices r : (x:ℝ) ≤ ((n+2).minFac:ℝ)^12 by exact_mod_cast r
  rw [← Real.log_le_log_iff (by linarith) (by positivity),log_pow]
  push_cast
  linarith only [u]

theorem few {x n : ℕ} (h : 2 < x) (d : n ≤ x) (a : Raw x n) :
    (n+2).primeFactors.card ≤ 12 := by
  have r := (Nat.minFac_prime (by omega : n+2 ≠ 1)).one_lt
  have l := large (by omega : 1 < x) a
  refine count (by omega : 0 < n+2) r le_rfl ?_
  rw [pow_succ]
  have z := Nat.mul_le_mul l (show 2 ≤ (n+2).minFac from r)
  omega

theorem lower_carrier {x n : ℕ} (j : ℕ) (h : (j+1)^12 < x)
    (a : Raw x n) : j+1 < (n+2).minFac := by
  have s : 1 ≤ (j+1)^12 := Nat.one_le_pow _ _ (by omega)
  exact lt_of_not_ge (fun y => not_lt.mpr ((large (by omega : 1 < x) a).trans
    (Nat.pow_le_pow_left y _)) h)



end
end Calculator.Branch
