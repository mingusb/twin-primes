module
public import FactCancellation

@[expose] public section


/-! A centered weight for the two excluded residue classes of q*r at
each odd prime. The first and second moments here are exact. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

def h (l : ℕ) : ℝ := 2 / ((l:ℝ)-2)

def weight (l : ℕ) (x : ZMod l) : ℝ :=
  if x = 0 ∨ x = 2 then -1 else h l

def admissible (q : ℕ) (S : Finset ℕ) :=
  ∀ l ∈ S, l.Prime ∧ 2 < l ∧ q.Coprime l

def modulus (S : Finset ℕ) := ∏ l ∈ S, l
def density (S : Finset ℕ) := ∏ l ∈ S, h l
def term (q : ℕ) (S : Finset ℕ) (r : ℕ) := ∏ l ∈ S, weight l (↑(q*r))

lemma h_pos {l : ℕ} (hl : 2 < l) : 0 < h l :=
  div_pos (by norm_num) (by exact_mod_cast sub_pos.mpr (show (2:ℝ) < l by exact_mod_cast hl))

lemma h_le {l : ℕ} (hl : 2 < l) : h l ≤ 2 := by
  have e : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
  rw [h, div_le_iff₀ (by linarith)]
  linarith

lemma density_pos {q : ℕ} {S : Finset ℕ} (a : admissible q S) : 0 < density S :=
  prod_pos (fun l hl => h_pos (a l hl).2.1)

lemma modulus_pos {q : ℕ} {S : Finset ℕ} (a : admissible q S) : 0 < modulus S :=
  prod_pos (fun l hl => (a l hl).1.pos)

lemma term_abs {q : ℕ} {S : Finset ℕ} (a : admissible q S) (r : ℕ) :
    |term q S r| ≤ modulus S := by
  induction S using Finset.induction_on with
  | empty => simp [term,modulus]
  | @insert l S hl ih =>
    have h3 := (a l (mem_insert_self ..)).2.1
    have ge : (2:ℝ) ≤ l := by exact_mod_cast h3.le
    have w : |weight l (↑(q*r))| ≤ l := by
      unfold weight
      split
      · rw [abs_neg,abs_one]; linarith
      · rw [abs_of_pos (h_pos h3)]
        exact (h_le h3).trans ge
    rw [term,modulus,prod_insert hl,prod_insert hl,abs_mul,Nat.cast_mul (α:=ℝ)]
    exact mul_le_mul w (ih (fun p hp => a p (mem_insert_of_mem hp)))
      (abs_nonneg _) (by positivity)

lemma sum_two {l : ℕ} [NeZero l] (hl : 2 < l) (u v : ℝ) :
    (∑ x : ZMod l, if x = 0 ∨ x = 2 then u else v) = 2*u + ((l:ℝ)-2)*v := by
  have ne : (2:ZMod l) ≠ 0 := by
    have e := mt (ZMod.natCast_eq_zero_iff 2 l).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hl)
    simpa using e
  have eq (x : ZMod l) : (if x = 0 ∨ x = 2 then u else v) =
      (if x=0 then u-v else 0) + (if x=2 then u-v else 0) + v := by
    by_cases h0 : x=0
    · subst x; simp [Ne.symm ne]
    by_cases h2 : x=2
    · subst x; simp [ne]
    simp [h0,h2]
  simp only [eq,sum_add_distrib,Fintype.sum_ite_eq',sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

lemma mean_zero {l : ℕ} [NeZero l] (hl : 2 < l) :
    (∑ x : ZMod l, weight l x) = 0 := by
  have e : (l:ℝ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  unfold weight
  rw [sum_two hl, h, mul_div_cancel₀ _ e]
  norm_num

lemma mean_product {l : ℕ} [NeZero l] (hl : 2 < l) :
    (∑ x : ZMod l, weight l x * weight l x) = l*h l := by
  have e : (l:ℝ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  have w (x : ZMod l) : weight l x * weight l x =
      if x=0 ∨ x=2 then 1 else h l*h l := by
    unfold weight
    split <;> simp
  simp only [w,sum_two hl,h]
  field_simp
  ring

#print axioms mean_zero
#print axioms mean_product
end
end ShiftTest.Facts.Sieve
