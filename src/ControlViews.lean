import ControlBarrier

/-! A caller may run any rule on the admitted summaries, even a rule
with no computability restriction. For sufficiently large j these data
alone cannot tell whether a pair occurs at distance two. -/
namespace Near.Controls
open Finset

structure Summary where
  total : ℕ
  residues : ℕ → ℕ
  starts : ℕ → Finset ℕ

def observe (j m : ℕ) (S : Finset ℕ) : Summary where
  total := S.card
  residues := frequency S m
  starts i := if 2 ≤ i ∧ i ≤ 4*j then hits S i else ∅

def admissible (j : ℕ) (S : Finset ℕ) :=
  (∀ p ∈ S, start j < p ∧ p ≤ 2^j ∧ p%2=1) ∧
  3*2^j ≤ 8*j*S.card ∧ 0 < nearby j S

variable {j m : ℕ} {A B : Finset ℕ}

theorem Matched.agree (u : Matched j m A B) : observe j m A = observe j m B := by
  have w : (fun i => if 2 ≤ i ∧ i ≤ 4*j then hits A i else ∅) =
      (fun i => if 2 ≤ i ∧ i ≤ 4*j then hits B i else ∅) := by
    funext i
    split
    · exact u.same i (by omega) (by omega)
    · rfl
  unfold observe
  rw [u.size,funext u.marginals,w]

theorem Matched.admissible (u : Matched j m A B) :
    Controls.admissible j A ∧ Controls.admissible j B :=
  ⟨⟨u.rangeA,u.denseA,u.evidence.1⟩,
    ⟨u.rangeB,by rw [← u.size]; exact u.denseA,u.evidence.1.trans_eq u.evidence.2⟩⟩

theorem impossible (hm : 0 < m) (hj : 512 ≤ j) (big : m ≤ j) :
    ¬ ∃ predict : Summary → Prop, ∀ S, admissible j S →
      (predict (observe j m S) ↔ 0 < (hits S 1).card) := by
  rintro ⟨rule,works⟩
  obtain ⟨A,B,u⟩ := obstruction hm hj big
  have trueA := (works A u.admissible.1).mpr
    (by rw [u.difference.1]; exact nonempty hj)
  rw [u.agree] at trueA
  have wrong := (works B u.admissible.2).mp trueA
  rw [u.difference.2] at wrong
  exact lt_irrefl _ wrong

def absoluteError (a b : ℕ) := (a-b)+(b-a)

theorem unavoidable (hm : 0 < m) (hj : 512 ≤ j) (big : m ≤ j)
    (estimate : Summary → ℕ) :
    ∃ S, admissible j S ∧
      copies j ≤ 2 * absoluteError (estimate (observe j m S)) (hits S 1).card := by
  obtain ⟨A,B,u⟩ := obstruction hm hj big
  by_cases e : 2*estimate (observe j m B) < copies j
  · refine ⟨A,u.admissible.1,?_⟩
    rw [u.agree,u.difference.1,absoluteError]
    omega
  refine ⟨B,u.admissible.2,?_⟩
  rw [u.difference.2,absoluteError]
  omega

#print axioms impossible
#print axioms unavoidable
end Near.Controls
