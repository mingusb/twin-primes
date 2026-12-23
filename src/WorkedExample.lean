import AutoResume
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-! Two case studies. The first shows why a perfect-looking screen needs
an error bound. The second runs the update algorithm on actual counts. -/
namespace PrimeWindows.Demo
open Finset AutoStack

def passes (n : ℕ) : Prop :=
  n % 3 ≠ 0 ∧ 2^(n-1) % n = 1 ∧ 3^(n-1) % n = 1

instance (n : ℕ) : Decidable (passes n) := by unfold passes; infer_instance

theorem same_answers :
    (Nat.Prime 1091 ∧ Nat.Prime 1093) ∧
    (Nat.Prime 1103 ∧ ¬Nat.Prime 1105 ∧ 1105 = 5*13*17) ∧
    passes 1091 ∧ passes 1093 ∧ passes 1103 ∧ passes 1105 := by decide +kernel

def starts : Finset ℕ := {53,59,65,71,77,83,89,95}
def left := starts.filter fun p => ¬p.Prime
def right := starts.filter fun p => ¬(p+2).Prime
def counts (i : Fin 3) :=
  if i = 0 then left.card else if i = 1 then right.card else (left ∪ right).card

def first : Rule counts :=
  ⟨0,fun _ => 3,fun _ _ _ => le_rfl,by decide +kernel⟩
def second : Rule counts :=
  ⟨1,fun _ => 3,fun _ _ _ => le_rfl,by decide +kernel⟩
def together : Rule counts :=
  ⟨2,fun u => u 0 + u 1,fun _ _ h => Nat.add_le_add (h _) (h _),card_union_le left right⟩

def initial (_ : Fin 3) := starts.card

theorem caps :
    close [together,first] initial 2 = 8 ∧
    close [together,second] initial 2 = 8 ∧
    close [together,first,second] initial 2 = 6 := by decide +kernel

/-- The joint result uses the proved one-sided counts and a union bound.
It never calls a primality test on a pair. -/
theorem certificate : 2 ≤ (starts \ (left ∪ right)).card := by
  have l : left ⊆ starts := filter_subset ..
  have r : right ⊆ starts := filter_subset ..
  have sub := union_subset l r
  have ceiling : counts ≤ initial := by
    intro i
    unfold counts initial
    split
    · exact card_le_card l
    split
    · exact card_le_card r
    exact card_le_card sub
  have h : (left ∪ right).card ≤ 6 :=
    (sound [together,first,second] ceiling 2).trans caps.2.2.le
  have u := card_sdiff_add_card_eq_card sub
  have v : starts.card = 8 := by decide +kernel
  omega

#print axioms same_answers
#print axioms caps
#print axioms certificate
end PrimeWindows.Demo
