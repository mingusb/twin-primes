import ChenFactorial

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
noncomputable section

/-- B i j is a certified lower bound for the sum of columns in [i,j).
The recursion combines any collection of overlapping intervals. -/
def cumulative (B : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (range (n+1)).attach.sup fun i =>
      cumulative B i.val + B i.val (n+1)
termination_by n => n
decreasing_by exact mem_range.mp i.property

def cheapest (B : ℕ → ℕ → ℕ) (i : ℕ) := cumulative B (i+1) - cumulative B i

def meets (B : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ n → B i j ≤ ∑ t ∈ Ico i j, N t

variable {B : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {n : ℕ}

theorem jump (B : ℕ → ℕ → ℕ) {i j : ℕ} (h : i < j) :
    cumulative B i + B i j ≤ cumulative B j := by
  rcases j with _|j
  · omega
  conv_rhs => rw [cumulative]
  exact le_sup (f:=fun u : ↥(range (j+1)) => cumulative B u.val + B u.val (j+1))
    (mem_attach _ ⟨i,mem_range.mpr h⟩)

theorem prefix_eq (B : ℕ → ℕ → ℕ) (j : ℕ) :
    (∑ i ∈ range j, cheapest B i) = cumulative B j := by
  induction j with
  | zero => rw [cumulative];simp
  | succ j ih =>
    rw [sum_range_succ,ih,cheapest]
    have := jump B (by omega : j < j+1)
    omega

theorem addition (N : ℕ → ℕ) {i j : ℕ} (v : i ≤ j) :
    (∑ t ∈ range i, N t) + (∑ t ∈ Ico i j, N t) = ∑ t ∈ range j, N t := by
  rw [sum_Ico_eq_sum_range,←sum_range_add,Nat.add_sub_of_le v]

theorem possible (B : ℕ → ℕ → ℕ) (n : ℕ) : meets B (cheapest B) n := by
  intro i j h _
  have t := addition (cheapest B) h.le
  rw [prefix_eq,prefix_eq] at t
  have := jump B h
  omega

/-- The same integer solution minimizes every prefix count. -/
theorem prefixes (v : meets B N n) (m : ℕ) (h : m ≤ n) :
    (∑ i ∈ range m, cheapest B i) ≤ ∑ i ∈ range m, N i := by
  rw [prefix_eq]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _|m
    · rw [cumulative];exact Nat.zero_le _
    rw [cumulative]
    apply Finset.sup_le
    intro i _
    have t := mem_range.mp i.property
    exact (Nat.add_le_add (ih i.val t (by omega)) (v i.val _ t h)).trans_eq (addition N t.le)

def payment (f : ℕ → ℝ) (N : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, f i * N i

/-- Exact simultaneous optimum, for every nonnegative nonincreasing
price vector. No linear programming or integrality gap is needed. -/
theorem minimum (v : meets B N n) {f : ℕ → ℝ} (a : ∀ i, 0 ≤ f i) (d : Antitone f) :
    payment f (cheapest B) n ≤ payment f N n := by
  let g (i : ℕ) := (N i:ℝ) - cheapest B i
  have t (m : ℕ) (h : m ≤ n) : 0 ≤ ∑ i ∈ range m, g i := by
    unfold g
    rw [sum_sub_distrib,sub_nonneg,←Nat.cast_sum,←Nat.cast_sum]
    exact Nat.cast_le.mpr (prefixes v m h)
  have j := sum_range_by_parts f g n
  simp only [smul_eq_mul] at j
  have p : 0 ≤ ∑ i ∈ range n, f i * g i := by
    rw [j]
    refine sub_nonneg.mpr (le_trans (b:=0) ?_ ?_)
    · apply sum_nonpos
      intro i m
      have u := mem_range.mp m
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (d (Nat.le_succ i))) (t _ (by omega))
    exact mul_nonneg (a _) (t _ le_rfl)
  simp only [g,mul_sub,sum_sub_distrib] at p
  exact sub_nonneg.mp p

theorem optimizer (B : ℕ → ℕ → ℕ) (n : ℕ) {f : ℕ → ℝ} (a : ∀ i, 0 ≤ f i) (d : Antitone f) :
    IsLeast {x | ∃ N, meets B N n ∧ x = payment f N n} (payment f (cheapest B) n) := by
  refine ⟨⟨_,possible B n,rfl⟩,?_⟩
  rintro _ ⟨N,v,rfl⟩
  exact minimum v a d

#print axioms prefixes
#print axioms minimum
#print axioms optimizer
end
end GapTwo.Chen
