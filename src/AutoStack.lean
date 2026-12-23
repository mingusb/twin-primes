import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Monotone.Basic

/-! A rule is a proved upper estimate for one named quantity in terms of
any number of the others. We allow cycles. Reapply all rules to the
improved values until none of the bounds moves. -/
namespace AutoStack
open Finset

variable {ι : Type*} [DecidableEq ι] {truth : ι → ℕ}

structure Rule (truth : ι → ℕ) where
  target : ι
  bound : (ι → ℕ) → ℕ
  mono : Monotone bound
  valid : truth target ≤ bound truth

def step (rs : List (Rule truth)) (u : ι → ℕ) (i : ι) : ℕ :=
  rs.foldr (fun r c => if i = r.target then min (r.bound u) c else c) (u i)

theorem step_iff {rs : List (Rule truth)} {u a : ι → ℕ} :
    a ≤ step rs u ↔ a ≤ u ∧ ∀ r ∈ rs, a r.target ≤ r.bound u := by
  induction rs with
  | nil => simp; rfl
  | cons r rs ih =>
    have h : a ≤ step (r::rs) u ↔ a ≤ step rs u ∧ a r.target ≤ r.bound u := by
      constructor
      · intro k
        constructor
        · intro i
          have e := k i
          change a i ≤ if i = r.target then min (r.bound u) (step rs u i) else step rs u i at e
          split at e
          · exact (le_min_iff.mp e).2
          · exact e
        · have e := k r.target
          rw [step, List.foldr_cons, ite_eq_left rfl] at e
          exact (le_min_iff.mp e).1
      · rintro ⟨k,h⟩ i
        change a i ≤ if i = r.target then min (r.bound u) (step rs u i) else step rs u i
        split
        · subst i
          exact le_min h (k _)
        · exact k i
    rw [h,ih,List.forall_mem_cons,and_assoc]
    exact and_congr_right fun _ => and_comm

def Satisfies (rs : List (Rule truth)) (a : ι → ℕ) : Prop :=
  ∀ r ∈ rs, a r.target ≤ r.bound a

theorem contract (rs : List (Rule truth)) (u : ι → ℕ) :
    step rs u ≤ u :=
  (step_iff.mp le_rfl).1

theorem preserves {rs : List (Rule truth)} {a u : ι → ℕ}
    (h : Satisfies rs a) (lo : a ≤ u) : a ≤ step rs u :=
  step_iff.mpr ⟨lo,fun r k => (h r k).trans (r.mono lo)⟩

variable [Fintype ι]

theorem progress (rs : List (Rule truth)) (u : ι → ℕ) (ne : step rs u ≠ u) :
    ∑ i, step rs u i < ∑ i, u i := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact sum_lt_sum (fun j _ => contract rs u j)
    ⟨i,mem_univ _,lt_of_le_of_ne (contract rs u i) h⟩

/-- Early exit is allowed. The decreasing integer sum supplies a proved
stopping bound even if the new facts form a cycle. -/
def run (rs : List (Rule truth)) : ℕ → (ι → ℕ) → (ι → ℕ)
  | 0, u => u
  | n+1, u => if step rs u = u then u else run rs n (step rs u)

def close (rs : List (Rule truth)) (u : ι → ℕ) := run rs (∑ i, u i) u

theorem run_spec (rs : List (Rule truth)) (n : ℕ) (u : ι → ℕ) (high : ∑ i, u i ≤ n) :
    run rs n u ≤ u ∧ Satisfies rs (run rs n u) ∧
      ∀ a, a ≤ u → Satisfies rs a → a ≤ run rs n u := by
  have fixed (v : ι → ℕ) (e : step rs v = v) : Satisfies rs v :=
    (step_iff.mp e.ge).2
  induction n generalizing u with
  | zero =>
    have eq : step rs u = u := by
      by_contra h
      exact (Nat.not_lt_zero _) ((progress rs u h).trans_le high)
    exact ⟨le_rfl,fixed _ eq,fun _ h _ => h⟩
  | succ n ih =>
    rw [run]
    split
    · rename_i e
      exact ⟨le_rfl,fixed _ e,fun _ h _ => h⟩
    · rename_i ne
      obtain ⟨a,b,c⟩ := ih (step rs u) (Nat.lt_succ_iff.mp ((progress rs u ne).trans_le high))
      exact ⟨a.trans (contract rs u),b,fun a hu h => c a (preserves h hu) h⟩

theorem spec (rs : List (Rule truth)) (u : ι → ℕ) :
    close rs u ≤ u ∧ Satisfies rs (close rs u) ∧
      ∀ a, a ≤ u → Satisfies rs a → a ≤ close rs u :=
  run_spec rs _ u le_rfl

theorem sound (rs : List (Rule truth)) {u : ι → ℕ} (h : truth ≤ u) :
    truth ≤ close rs u :=
  (spec rs u).2.2 _ h (fun r _ => r.valid)

#print axioms spec
#print axioms sound

end AutoStack
