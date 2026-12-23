module
public import Gap156

@[expose] public section


/-! If short gaps eventually stop, every sufficiently late pair of primes
less than twice the next possible distance apart must be consecutive.
A finite family of admissible tuples therefore gives simultaneous tests
on a single set of recurring gaps. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section




theorem separation (no : ¬ RecursWithin 154) :
    ∃ B, ∀ p q, B < p → p < q → p.Prime → q.Prime → 156 ≤ q-p := by
  unfold RecursWithin at no
  push Not at no
  obtain ⟨b,hb⟩ := no
  refine ⟨max b 2, fun p q hp lt a c => ?_⟩
  obtain ⟨r,rq,h⟩ := shorten a c lt
  have jump := hb p (by omega) r h
  have ap := a.eq_two_or_odd
  have cp := c.eq_two_or_odd
  omega


def Explains (g : Finset ℕ) (r : List ℕ) := ∃ d ∈ r, d ∈ g

def Witness (D : ℕ) (r : List ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = 34 ∧ Admissible s ∧
    (∀ i ∈ s, ∀ j ∈ s, 156 ≤ j-i → j-i ≤ D ∧ j-i ∈ r)


end

/-- A positive answer excludes every set of at most k recurring gap sizes.
Pick any hit in the first row and delete every row it already explains. -/
def rulesOut : ℕ → List (List ℕ) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | k+1, r :: rs => r.all fun d => rulesOut k (rs.filter fun a => !(a.contains d))

theorem rulesOut_sound {k : ℕ} {rows : List (List ℕ)} {g : Finset ℕ}
    (test : rulesOut k rows = true) (valid : ∀ r ∈ rows, Explains g r) :
    k < g.card := by
  induction k generalizing rows g with
  | zero =>
    cases rows with
    | nil => simp [rulesOut] at test
    | cons r rs =>
      obtain ⟨d,_,hd⟩ := valid r (by simp)
      exact Finset.card_pos.mpr ⟨d,hd⟩
  | succ k ih =>
    cases rows with
    | nil => simp [rulesOut] at test
    | cons r rs =>
      obtain ⟨d,hr,hd⟩ := valid r (by simp)
      rw [rulesOut,List.all_eq_true] at test
      have step : k < (g.erase d).card := by
        apply ih (test d hr)
        intro a ha
        obtain ⟨ar,out⟩ := List.mem_filter.mp ha
        obtain ⟨e,he,hg⟩ := valid a (by simp [ar])
        refine ⟨e,he,mem_erase.mpr ⟨?_,hg⟩⟩
        rintro rfl
        simp [he] at out
      have same := card_erase_add_one hd
      omega


#print axioms separation
#print axioms rulesOut_sound
end PrimeWindows.Gap
