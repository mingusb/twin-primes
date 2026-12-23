import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Check the proposed general estimate in arXiv:1903.09257v8, Theorem 2.2,
at shift two. This is a statement about arbitrary positive functions. -/
namespace FixedShiftCheck
open Finset
noncomputable section

def small (n : ℕ) : ℝ := 1 / (((n:ℝ)+1) * (n+2))
def f (n : ℕ) : ℝ := if n % 4 = 0 then 1 else small n

def pairs (g : ℕ → ℝ) (x : ℕ) := ∑ n ∈ Icc 1 x, g n * g (n+2)
def total (g : ℕ → ℝ) (x : ℕ) :=
  ∑ n ∈ Icc 2 x, g n * ∑ j ∈ Icc 1 (n-1), g j

theorem bounds (n : ℕ) : 0 < f n ∧ f n ≤ 1 := by
  unfold f small
  split
  · exact ⟨one_pos,le_rfl⟩
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem local_pair (n : ℕ) : f n * f (n+2) ≤ small n := by
  by_cases h : n % 4 = 0
  · have k : (n+2) % 4 ≠ 0 := by omega
    simp only [f,ite_eq_left h,ite_eq_right k,one_mul,small]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (mul_le_of_le_one_right (bounds n).1.le (bounds (n+2)).2).trans_eq
    (by simp [f,h])

theorem pair_bound {x : ℕ} (hx : 1 ≤ x) : 0 < pairs f x ∧ pairs f x < 1/2 := by
  refine ⟨sum_pos (fun i _ => mul_pos (bounds i).1 (bounds _).1)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hx⟩⟩,?_⟩
  let g : ℕ → ℝ := fun j => -(1 / ((j:ℝ)+1))
  have eq (j : ℕ) : small j = g (j+1) - g j := by
    unfold small g
    push_cast
    field_simp
    ring
  apply lt_of_le_of_lt (sum_le_sum (s:=Icc 1 x) (fun i _ => local_pair i))
  simp only [eq]
  rw [sum_Icc_sub hx g]
  have h : g (x+1) < 0 := by unfold g; exact neg_neg_of_pos (by positivity)
  have t : g 1 = -(1/2) := by norm_num [g]
  linarith

theorem inner_bound (k n : ℕ) (hn : 4*k < n) :
    (k:ℝ) ≤ ∑ j ∈ Icc 1 (n-1), f j := by
  let b (i : ℕ) := 4*(i+1)
  have u : (range k).image b ⊆ Icc 1 (n-1) := by
    intro j hj
    obtain ⟨i,v,rfl⟩ := mem_image.mp hj
    rw [mem_range] at v
    rw [mem_Icc]
    unfold b
    omega
  have s := sum_le_sum_of_subset_of_nonneg (f:=f) u (fun j _ _ => (bounds j).1.le)
  rw [sum_image (by intro i _ j _ h; unfold b at h; omega)] at s
  simpa [b,f] using s

theorem total_bound (k : ℕ) : (k:ℝ)^2 ≤ total f (8*k) := by
  let b (i : ℕ) := 4*k+4*(i+1)
  let term (n : ℕ) := f n * ∑ j ∈ Icc 1 (n-1), f j
  have u : (range k).image b ⊆ Icc 2 (8*k) := by
    intro j hj
    obtain ⟨i,v,rfl⟩ := mem_image.mp hj
    rw [mem_range] at v
    rw [mem_Icc]
    unfold b
    omega
  change (k:ℝ)^2 ≤ ∑ n ∈ Icc 2 (8*k), term n
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg u (fun n _ _ =>
    mul_nonneg (bounds n).1.le (sum_nonneg (fun j _ => (bounds j).1.le))))
  rw [sum_image (by intro i _ j _ h; unfold b at h; omega)]
  have e (i : ℕ) (_ : i ∈ range k) : (k:ℝ) ≤ term (b i) := by
    have hb : (b i)%4 = 0 := by unfold b; omega
    have z : f (b i) = 1 := ite_eq_left hb
    rw [show term (b i) = f (b i) * ∑ j ∈ Icc 1 (b i-1), f j from rfl,z,one_mul]
    exact inner_bound k _ (by unfold b; omega)
  simpa only [sum_const,card_range,nsmul_eq_mul,sq] using sum_le_sum e

/-- A single strictly positive bounded function defeats every fixed constant,
even if the estimate is required only after an arbitrary starting point. -/
theorem fails (C : ℝ) (hc : 0 < C) (start : ℕ) :
    ∃ x : ℕ, start < x ∧ 0 < pairs f x ∧
      pairs f x < 1 / (C * x) * total f x := by
  obtain ⟨j,v⟩ := exists_nat_gt (4*C)
  let k := j+start+1
  have hk : 0 < k := by unfold k; omega
  have w : 4*C < (k:ℝ) := v.trans_le (by exact_mod_cast (show j ≤ k by unfold k; omega))
  obtain ⟨a,b⟩ := pair_bound (x:=8*k) (by omega)
  refine ⟨8*k,by unfold k; omega,a,?_⟩
  rw [one_div,lt_inv_mul_iff₀ (by positivity)]
  have z := mul_lt_mul_of_pos_left b (show 0 < C * (↑(8*k):ℝ) by positivity)
  push_cast at z ⊢
  linarith only [z,total_bound k,mul_lt_mul_of_pos_right w (by exact_mod_cast hk : 0 < (k:ℝ))]

#print axioms bounds
#print axioms pair_bound
#print axioms total_bound
#print axioms fails
end
end FixedShiftCheck
