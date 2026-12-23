import ChenRecover

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

variable {X M : ℕ} {r R ε : ℝ} {f : ℝ → ℝ}

def information (X : ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ j b, j < b → B j b ≤ ∑ d ∈ Ico j b, countAt X d

/-- Maximize the lower bound across every available starting offset.
If there are too few readings, the empty maximum is zero. -/
def inferred (M : ℕ) (f : ℝ → ℝ) (r R ε : ℝ) (j b : ℕ) :=
  (range (M-j)).sup fun i =>
    demand j b (R/2^i) ε (delta f j (r/2^i)) (delta f j (r/2^i/2))

theorem automatic (p : 0 < r) (a : r ≤ R) (h : R ≤ 1/2) (obs : accurate X M r ε f) :
    information X (inferred M f r R ε) := by
  intro j b l
  unfold inferred
  apply Finset.sup_le
  intro i m
  have u := mem_range.mp m
  refine infer l (by positivity : 0 < r/2^i) (div_le_div_of_nonneg_right a (by positivity))
    ((div_le_self (p.le.trans a) (one_le_pow₀ (by norm_num))).trans h) ?_
  intro k d
  rw [div_div,←pow_add]
  exact obs (i+k) (by omega)

variable {A B : ℕ → ℕ → ℕ}
theorem joint (u : information X A) (v : information X B) :
    information X (fun j b => max (A j b) (B j b)) :=
  fun j b l => max_le (u j b l) (v j b l)

def offset (h : ℕ) (B : ℕ → ℕ → ℕ) (i j : ℕ) := B (h+i) (h+j)

theorem shifted (v : information X B) (h n : ℕ) :
    meets (offset h B) (fun j => countAt X (h+j)) n := by
  intro i j l _
  rw [sum_Ico_add,Nat.add_comm i h,Nat.add_comm j h]
  exact v (h+i) (h+j) (by omega)

def refund (B : ℕ → ℕ → ℕ) (n m : ℕ) (t : ℝ) :=
  rebate m t (offset (m+1) B) (n-(m+1))

theorem guaranteed (v : information X B) {a : ℝ} (p : 0 ≤ a) (u : a ≤ r) (b : r ≤ 1/2) (n m : ℕ) :
    refund B n m a ≤ debt m r X / gain m :=
  deduction (shifted v (m+1) _) p u b

theorem refund_pos (B : ℕ → ℕ → ℕ) {a : ℝ} (p : 0 ≤ a) (n m : ℕ) : 0 ≤ refund B n m a :=
  by
    unfold refund rebate payment
    exact sum_nonneg (fun _ _ => mul_nonneg (positive_penalty p _ _) (Nat.cast_nonneg _))

theorem refund_mono {a : ℝ} (p : 0 ≤ a) (b : a ≤ 1/2) (n m : ℕ)
    (l : ∀ i j, i < j → A i j ≤ B i j) :
    refund A n m a ≤ refund B n m a := by
  refine minimum ?_ (positive_penalty p _) (decreasing_penalty p b _)
  intro i j k h
  exact (l _ _ (Nat.add_lt_add_left k (m+1))).trans
    (possible (offset (m+1) B) _ i j k h)

#print axioms automatic
#print axioms joint
#print axioms guaranteed
#print axioms refund_mono
end
end GapTwo.Chen
