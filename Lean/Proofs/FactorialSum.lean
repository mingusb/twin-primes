module
public import TiltTotal
public import SwitchEstimate

@[expose] public section


/-! Put a weight on an unordered set of small prime factors. The
factorial must survive until the final estimate. -/
namespace GapTwo.Ford
open Strip Strip.Survivor Filter Finset Real Classical
noncomputable section

theorem first_order {a b : ℝ} (x : 0 ≤ a) (y : 0 ≤ b) (j : ℕ) :
    b^(j+1) + ((j:ℝ)+1)*a*b^j ≤ (a+b)^(j+1) := by
  induction j with
  | zero => norm_num; exact (add_comm _ _).le
  | succ j ih =>
    have z := mul_le_mul_of_nonneg_right ih (add_nonneg x y)
    have t : 0 ≤ ((j:ℝ)+1)*a^2*b^j := by positivity
    rw [pow_succ (a+b)]
    push_cast
    simp only [pow_succ] at z ⊢
    linarith only [z,t]

def elementary (P : Finset ℕ) (j : ℕ) (f : ℕ → ℝ) :=
  ∑ S ∈ P.powersetCard j, ∏ q ∈ S, f q

theorem factorial {P : Finset ℕ} {f : ℕ → ℝ} (h : ∀ q ∈ P, 0 ≤ f q) (j : ℕ) :
    (j.factorial:ℝ) * elementary P j f ≤ (∑ q ∈ P, f q)^j := by
  induction P using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp [elementary]
    | succ j => simp [elementary,powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < j+1)]
  | @insert q P w ih =>
    cases j with
    | zero => simp [elementary]
    | succ j =>
      have x := h q (mem_insert_self _ _)
      have l : ∀ r ∈ P, 0 ≤ f r := fun _ m => h _ (mem_insert_of_mem m)
      have g : elementary (insert q P) (j+1) f ≤
          elementary P (j+1) f + f q * elementary P j f := by
        unfold elementary
        rw [powersetCard_succ_insert w, Finset.mul_sum]
        have u : ∀ T ∈ (P.powersetCard j).image (insert q), 0 ≤ ∏ r ∈ T, f r := by
          intro T m
          obtain ⟨S,t,rfl⟩ := mem_image.mp m
          exact prod_nonneg (fun r i => h _ ((insert_subset_insert q (mem_powersetCard.mp t).1) i))
        rw [sum_union (by
          apply disjoint_left.mpr
          intro s i t
          obtain ⟨S,_,rfl⟩ := mem_image.mp t
          exact w ((mem_powersetCard.mp i).1 (mem_insert_self _ _)))]
        refine add_le_add le_rfl ((sum_image_le_of_nonneg u).trans_eq ?_)
        apply sum_congr rfl
        intro s m
        exact prod_insert (fun v => w ((mem_powersetCard.mp m).1 v))
      rw [sum_insert w]
      refine (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans
        (le_trans ?_ (first_order x (sum_nonneg l) j))
      rw [mul_add]
      refine add_le_add (ih l (j+1)) ?_
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      convert mul_le_mul_of_nonneg_left (ih l j) (show 0 ≤ ((j:ℝ)+1)*f q by positivity) using 1
      ring

#print axioms factorial
end
end GapTwo.Ford
