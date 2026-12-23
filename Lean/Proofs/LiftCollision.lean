module
public import LiftSeven

@[expose] public section


/-! The ambiguity example uses nonnegative coefficients before the
substitution t ↦ -t. Keep all arguments in finite sums. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def poly (n : ℕ) (f : ℕ → ℝ) (z : ℝ) := ∑ j ∈ range (n+1), f j * z^j
def widen (n : ℕ) (u : ℝ) (f : ℕ → ℝ) (j : ℕ) :=
  (if j ≤ n then f j else 0) + if j = 0 then 0 else u*f (j-1)
def coefs (u : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | n+1 => widen n (2^n*u) (coefs u n)

theorem multiply (n : ℕ) (u : ℝ) (f : ℕ → ℝ) (z : ℝ) :
    poly (n+1) (widen n u f) z = (1+u*z)*poly n f z := by
  simp only [poly,widen,add_mul,sum_add_distrib]
  rw [sum_range_succ,sum_range_succ' (fun j => (if j=0 then (0:ℝ) else u*f (j-1))*z^j)]
  have h : (∑ j ∈ range (n+1), (if j ≤ n then f j else 0) * z^j) = poly n f z := by
    exact sum_congr rfl fun j m => by rw [if_pos (Nat.le_of_lt_succ (mem_range.mp m))]
  have l : (∑ j ∈ range (n+1), (if j+1=0 then (0:ℝ) else u*f (j+1-1))*z^(j+1)) =
      u*z*poly n f z := by
    rw [poly,Finset.mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,pow_succ]
    ring
  rw [h,l,if_neg (Nat.not_succ_le_self n),if_pos rfl]
  unfold poly
  ring

theorem coef_zero (n : ℕ) (u : ℝ) : coefs u n 0 = 1 := by
  induction n <;> simp_all [coefs,widen]

theorem coef_pos {u : ℝ} (a : 0 ≤ u) (n j : ℕ) : 0 ≤ coefs u n j := by
  induction n generalizing j with
  | zero => simp [coefs]
  | succ n ih =>
    rw [coefs,widen]
    exact add_nonneg (ite_nonneg (ih _) le_rfl) (ite_nonneg le_rfl
      (mul_nonneg (by positivity) (ih _)))

theorem coef_expansion (u z : ℝ) (n : ℕ) :
    poly n (coefs u n) z = ∏ i ∈ range n, (1+2^i*u*z) := by
  induction n with
  | zero => simp [poly,coefs]
  | succ n ih => rw [coefs,multiply,ih,prod_range_succ,mul_comm]

theorem vanishes {r : ℝ} (a : 0 < r) {n i : ℕ} (v : i < n) :
    poly n (coefs (1/r) n) (-(r/2^i)) = 0 := by
  rw [coef_expansion]
  apply prod_eq_zero (mem_range.mpr v)
  field_simp
  ring

theorem total_coef {u U : ℝ} (p : 0 ≤ u) (q : u ≤ U) (n : ℕ) :
    ∑ j ∈ range (n+1), coefs u n j ≤ ∏ i ∈ range n, (1+2^i*U) := by
  have y := coef_expansion u 1 n
  simp only [poly,one_pow,mul_one] at y
  rw [y]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ _ => by gcongr)



end
end GapTwo.Lift
