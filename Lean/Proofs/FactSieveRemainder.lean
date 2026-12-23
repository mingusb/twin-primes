module
public import FactSieveCost

@[expose] public section


/-! Replace the maximum over the last period by its total absolute sum.
This keeps the dependence on the number of distinct prime factors. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

def charge (S : Finset ℕ) : ℝ := 4^S.card

lemma mean_abs {l : ℕ} [NeZero l] (hl : 2 < l) :
    (∑ x : ZMod l, |weight l x|) = 4 := by
  have w (x : ZMod l) : |weight l x| =
      if x = 0 ∨ x = 2 then 1 else h l := by
    unfold weight
    split
    · simp
    · exact abs_of_pos (h_pos hl)
  have e : (l:ℝ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  simp only [w,sum_two hl,h,mul_div_cancel₀ _ e]
  norm_num

lemma abs_product {l : ℕ} [NeZero l] (hl : 2 < l) :
    (∑ x : ZMod l, |weight l x * weight l x|) ≤ 16 := by
  have w (x : ZMod l) : |weight l x * weight l x| = weight l x * weight l x :=
    abs_of_nonneg (mul_self_nonneg _)
  simp only [w,mean_product hl]
  have e : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
  rw [h,← mul_div_assoc,div_le_iff₀ (by linarith)]
  linarith

lemma total_abs {q : ℕ} {S T : Finset ℕ} (a : admissible q S) (b : admissible q T) :
    (∑ n ∈ range (modulus (S ∪ T)), |term q S n * term q T n|) ≤ charge S * charge T := by
  have c := admissible_union a b
  let g := fun (l : ℕ) (x : ZMod l) => |pairFn S T l x|
  have eq (n : ℕ) : |term q S n * term q T n| =
      ∏ l ∈ S ∪ T, g l (↑(q*n)) := by
    rw [pair_at,Finset.abs_prod]
  simp only [eq]
  rw [residue_sum c g]
  have rhs : charge S * charge T =
      ∏ l ∈ S ∪ T, ((if l ∈ S then (4:ℝ) else 1) * (if l ∈ T then 4 else 1)) := by
    have s : (S ∪ T).filter (· ∈ S) = S := by ext; simp
    have t : (S ∪ T).filter (· ∈ T) = T := by ext; simp
    rw [prod_mul_distrib,← prod_filter,← prod_filter,s,t,prod_const,prod_const]
    rfl
  rw [rhs]
  refine Finset.prod_le_prod₀ (fun l _ => sum_nonneg (fun _ _ => abs_nonneg _)) ?_
  intro l hl
  let : NeZero l := ⟨(c l hl).1.ne_zero⟩
  have i := (c l hl).2.1
  rw [to_field]
  by_cases t : l ∈ T
  · by_cases s : l ∈ S
    · simp only [g,pairFn,ite_eq_left s,ite_eq_left t]
      convert abs_product i using 1
      norm_num
    simpa only [g,pairFn,ite_eq_right s,ite_eq_left t,one_mul] using (mean_abs i).le
  have s := (mem_union.mp hl).resolve_right t
  simpa only [g,pairFn,ite_eq_left s,ite_eq_right t,mul_one] using (mean_abs i).le

#print axioms total_abs
lemma incomplete_abs (f : ℕ → ℝ) {P : ℕ} {μ V : ℝ}
    (hp : 0 < P) (hn : 0 ≤ μ)
    (full : ∑ r ∈ range P, f r = P*μ) (period : ∀ r, f (P+r) = f r)
    (bound : ∑ r ∈ range P, |f r| ≤ V) (L : ℕ) :
    ∑ r ∈ range L, f r ≤ L*μ + V := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases lo : L < P
    · have le : (∑ r ∈ range L, f r) ≤ ∑ r ∈ range P, |f r| :=
        (sum_le_sum (fun r _ => le_abs_self (f r))).trans
          (sum_le_sum_of_subset_of_nonneg (range_mono lo.le) (fun _ _ _ => abs_nonneg _))
      exact (le.trans bound).trans (le_add_of_nonneg_left (by positivity))
    have step := ih (L-P) (by omega)
    have eq : P + (L-P) = L := by omega
    conv_lhs => rw [← eq,sum_range_add,full]
    simp only [period]
    have e : (P:ℝ) + ↑(L-P) = L := by exact_mod_cast eq
    rw [← e,add_mul,add_assoc]
    exact add_le_add_right step _





end
end ShiftTest.Facts.Sieve
