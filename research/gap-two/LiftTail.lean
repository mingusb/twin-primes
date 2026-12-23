import LiftTables

/-! A bound on the unsuppressed factor classes. The estimate at
twice the sampling point controls everything beyond a finite head. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
open GapTwo.Moments
noncomputable section

def tail (h : ℕ) (r : ℝ) (X : ℕ) :=
  ∑ p ∈ primes X, if h ≤ cardFactors (p+2)-1 then r^(cardFactors (p+2)-1) else 0

theorem tail_cut {r : ℝ} (v : 0 ≤ r) (h X n : ℕ) :
    tail h r X ≤ (∑ i ∈ range n, term r X (h+i)) + (1/2:ℝ)^n * Soft.mass (2*r) X := by
  simp only [tail,Soft.mass,Tail.total,term,Thin.exactCount,
    ←sum_boole,sum_mul,Finset.mul_sum]
  rw [sum_comm,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  have t := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
  generalize cardFactors (p+2) = k at t ⊢
  have u := fun i (_ : i ∈ range n) =>
    (show 0 ≤ (if k = h+i+1 then (1:ℝ) else 0) * r^(h+i) from
      mul_nonneg (by split <;> norm_num) (pow_nonneg v _))
  have a : 0 ≤ (1/2:ℝ)^n * (2*r)^(k-1) := by positivity
  split
  next l =>
    rcases lt_or_ge (k-1-h) n with b|b
    · refine le_add_of_le_of_nonneg ?_ a
      refine le_trans ?_ (single_le_sum u (mem_range.mpr b))
      rw [if_pos (by omega),one_mul,show h+(k-1-h) = k-1 by omega]
    refine le_add_of_nonneg_of_le (sum_nonneg u) ?_
    have z := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show n ≤ k-1 by omega)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right z (pow_nonneg (by positivity : 0 ≤ 2*r) _))
    rw [←mul_pow,show 1/2*(2*r)=r by ring]
  next => exact add_nonneg (sum_nonneg u) a

theorem tail_loss {h m X : ℕ} (k : h ≤ m+1)
    {z : ℝ} (u : 0 ≤ z) :
    (capacity m:ℝ) * debt m ((1/2)*z) X ≤ gain m * tail h z X := by
  have b : 0 ≤ gain m := zero_le_one.trans (gain_ge _)
  simp only [debt,tail,Finset.mul_sum]
  apply sum_le_sum
  intro p _
  split
  next v =>
    rw [mul_zero]
    split <;> positivity
  next v =>
    have a := index v
    generalize cardFactors (p+2)-1 = j at *
    by_cases i : j ≤ m
    · rw [zero_after a i,zero_mul,mul_zero]
      split <;> positivity
    rw [if_pos (by omega),mul_pow]
    have t := one_price (m:=m) a (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
    rw [div_pow _ _ (m+1),one_pow,←mul_div_assoc, mul_one,le_div_iff₀ (by positivity)] at t
    rw [capacity,Nat.cast_pow,Nat.cast_ofNat,tri,pow_add]
    convert mul_le_mul_of_nonneg_right t (pow_nonneg u j) using 1
    ring

def invfact (h : ℕ) : ℝ := 1 / h.factorial
def cover (h : ℕ) := (1+1/(h:ℝ))*invfact h

theorem telescope {h : ℕ} (l : 0 < h) :
    invfact h + cover (h+1) < cover h := by
  have t : 0 < (h:ℝ) := by exact_mod_cast l
  unfold cover invfact
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  linarith only

theorem series_budget {h : ℕ} (l : 0 < h) (n : ℕ) :
    ∑ i ∈ range n, invfact (h+i) ≤ invfact h + cover (h+1) := by
  have w (j : ℕ) (p : 0 < j) (n : ℕ) :
      ∑ i ∈ range n, invfact (j+i) ≤ cover j := by
    induction n generalizing j with
    | zero => simp only [range_zero,sum_empty]; unfold cover invfact; positivity
    | succ n ih =>
      rw [sum_range_succ',Nat.add_zero,add_comm]
      rw [show (fun i => invfact (j+(i+1))) = (fun i => invfact (j+1+i)) by funext i;congr 1;omega]
      exact (add_le_add le_rfl (ih (j+1) (by omega))).trans (telescope p).le
  cases n with
  | zero => simp only [range_zero,sum_empty];unfold cover invfact;positivity
  | succ n =>
    rw [sum_range_succ',Nat.add_zero,add_comm]
    rw [show (fun i => invfact (h+(i+1))) = (fun i => invfact (h+1+i)) by funext i;congr 1;omega]
    exact add_le_add le_rfl (w _ (by omega) n)

#print axioms tail_loss
#print axioms series_budget
end
end GapTwo.Lift
