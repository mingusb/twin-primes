module
public import LivePool

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-! Finite support of the signed count in Ibarra §7.1. We omit the
two end points and all nonsquarefree products from the start. -/
def starts (x : ℕ) := (Icc 1 x).filter Nat.Prime
def fac (p : ℕ) := (p+2).primeFactors
def clean (x p : ℕ) := ∀ q ∈ fac p, x ≤ q^12
def supp (x : ℕ) := (starts x).filter fun p => p+2 ≤ x ∧ Squarefree (p+2) ∧ clean x p
def band (x p : ℕ) (b c : ℝ) := (fac p).filter fun q => b ≤ size x q ∧ size x q < c
def smalls (x p : ℕ) := (fac p).filter fun q => size x q < 5/36
def middle (x p : ℕ) := band x p (5/36) (2/7)
def top (x p : ℕ) := band x p (2/7) (1/3)
def k (x p : ℕ) := (smalls x p).card
def l (x p : ℕ) := (middle x p).card
def j (x p : ℕ) := (top x p).card

variable {x p : ℕ}
theorem spec (h : p ∈ supp x) :
    p ∈ starts x ∧ p+2 ≤ x ∧ Squarefree (p+2) ∧ clean x p := by
  exact mem_filter.mp h
theorem scale (h : p ∈ supp x) : 1 < (x:ℝ) := by
  exact_mod_cast (show 1 < x from lt_of_lt_of_le (by omega) (spec h).2.1)
theorem inside (h : p ∈ supp x) {q : ℕ} (u : q ∈ fac p) : 1/12 ≤ size x q := by
  have L := log_le_log (by linarith [scale h] : 0 < (x:ℝ))
    (show (x:ℝ) ≤ (q:ℝ)^12 by exact_mod_cast (spec h).2.2.2 q u)
  rw [log_pow] at L
  rw [size,le_div_iff₀ (log_pos (scale h))]
  norm_num at L
  linarith
theorem order (h : p ∈ supp x) {r s : ℕ} (u : r ∈ fac p) (v : r < s) :
    size x r < size x s := by
  exact div_lt_div_of_pos_right
    (log_lt_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors u).pos)
      (by exact_mod_cast v)) (log_pos (scale h))
theorem budget (h : p ∈ supp x) : ∑ q ∈ fac p, size x q ≤ 1 := by
  have H : ∏ q ∈ fac p, (q:ℝ) = ((p+2:ℕ):ℝ) := by
    rw [← Nat.cast_prod]; exact congrArg Nat.cast (Nat.prod_primeFactors_of_squarefree (spec h).2.2.1)
  have F : ∀ q ∈ fac p, (q:ℝ) ≠ 0 :=
    fun q t => by exact_mod_cast (Nat.prime_of_mem_primeFactors t).ne_zero
  simp only [size, ← Finset.sum_div, ← log_prod F,H]
  rw [div_le_iff₀ (log_pos (scale h)),one_mul]
  exact log_le_log (by positivity) (by exact_mod_cast (spec h).2.1)
theorem singles_at (h : p ∈ supp x) :
    top x p = ((p+2).primeFactors.filter fun q => x^2 ≤ q^7 ∧ q^3 < x) := by
  ext q
  unfold top band fac
  rw [mem_filter,mem_filter,and_congr_right_iff]
  intro t
  have g : 0 < (q:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors t).pos
  have X := log_pos (scale h)
  have xx : 0 < (x:ℝ) := by linarith [scale h]
  have a : x^2 ≤ q^7 ↔ log ((x:ℝ)^2) ≤ log ((q:ℝ)^7) := by
    rw [log_le_log_iff (by positivity) (by positivity)]; norm_cast
  have b : q^3 < x ↔ log ((q:ℝ)^3) < log (x:ℝ) := by
    rw [log_lt_log_iff (by positivity) xx]; norm_cast
  rw [size,le_div_iff₀ X,div_lt_iff₀ X,a,b,log_pow,log_pow,log_pow]
  norm_num
  constructor <;> rintro ⟨e,f⟩ <;> constructor <;> linarith

theorem four_cost (h : p ∈ supp x) :
    (fac p).card / (3:ℝ) - (k x p:ℝ)/4 - 7*(l x p:ℝ)/36 - (j x p:ℝ)/21 ≤ 1 := by
  have H : ∑ q ∈ fac p, ((1:ℝ)/3 -
      (if size x q < 5/36 then 1 else 0)/4 -
      7*(if 5/36 ≤ size x q ∧ size x q < 2/7 then 1 else 0)/36 -
      (if 2/7 ≤ size x q ∧ size x q < 1/3 then 1 else 0)/21) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (budget h)
    intro q a
    have z := inside h a
    by_cases v : size x q < 5/36
    · simp only [ite_eq_left v,ite_eq_right (show ¬(5/36 ≤ size x q ∧ size x q < 2/7) from by rintro ⟨m,_⟩; linarith),
        ite_eq_right (show ¬(2/7 ≤ size x q ∧ size x q < 1/3) from by rintro ⟨m,_⟩; linarith)]
      linarith
    rw [ite_eq_right v]
    by_cases u : size x q < 2/7
    · rw [ite_eq_left ⟨le_of_not_gt v,u⟩,ite_eq_right (show ¬(2/7 ≤ size x q ∧ size x q < 1/3) from by rintro ⟨m,_⟩; linarith)]
      linarith
    rw [ite_eq_right (show ¬(5/36 ≤ size x q ∧ size x q < 2/7) from fun z => u z.2)]
    by_cases w : size x q < 1/3
    · rw [ite_eq_left ⟨le_of_not_gt u,w⟩]; linarith
    rw [ite_eq_right (show ¬(2/7 ≤ size x q ∧ size x q < 1/3) from fun z => w z.2)]; linarith
  simp only [sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,sum_boole,sum_const,
    nsmul_eq_mul] at H
  unfold k l j smalls middle top band
  linarith only [H]
#print axioms four_cost

end
end Calculator.ChenCharge
