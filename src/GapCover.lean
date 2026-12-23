import GapExtension

/-! If a particular residue explains the first obstruction, discard
all lists explained by it, and remove incompatible residues from all
remaining lists. An empty list makes simultaneous failure impossible. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

def reduce (e : ℕ × ℕ) (R : List Exceptions) : List Exceptions :=
  (R.filter fun E => !(E.contains e)).map fun E => E.filter fun f => f.1 != e.1

def impossible : ℕ → List Exceptions → Bool
  | _, [] => false
  | 0, _ :: _ => false
  | n+1, E :: R => R.any List.isEmpty || E.all fun e => impossible n (reduce e R)

theorem reduce_ok {x : ℕ} {R : List Exceptions} {e : ℕ × ℕ}
    (valid : ∀ E ∈ R, Blocked x E) (m : x%e.1 = e.2) :
    ∀ E ∈ reduce e R, Blocked x E := by
  intro E h
  obtain ⟨A,a,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,c⟩ := List.mem_filter.mp a
  obtain ⟨f,mf,hf⟩ := valid A b
  refine ⟨f,List.mem_filter.mpr ⟨mf,?_⟩,hf⟩
  have ne : f.1 ≠ e.1 := by
    intro q
    have eq : f = e := Prod.ext q (by rw [←hf,←m,q])
    rw [eq] at mf
    simp [mf] at c
  simpa using ne

theorem impossible_sound {x k : ℕ} {R : List Exceptions}
    (proof : impossible k R = true) : ∃ E ∈ R, ¬ Blocked x E := by
  by_contra! all
  induction k generalizing R with
  | zero => cases R <;> simp [impossible] at proof
  | succ n ih =>
    cases R with
    | nil => simp [impossible] at proof
    | cons E R =>
      have other (B) (b : B ∈ R) := all B (List.mem_cons_of_mem _ b)
      obtain ⟨e,a,h⟩ := all E (List.mem_cons_self ..)
      rw [impossible,Bool.or_eq_true] at proof
      rcases proof with blank|again
      · obtain ⟨A,m,hA⟩ := List.any_eq_true.mp blank
        obtain ⟨f,mem,_⟩ := other A m
        cases A <;> simp_all
      exact ih (List.all_eq_true.mp again e a) (reduce_ok other h)

theorem cover_forces {R : List Exceptions} {k : ℕ} (ext : ∀ E ∈ R, Extends E)
    (proof : impossible k R = true) (src : LocalScores) (no : ¬RecursWithin 154)
    {x : ℕ} (pos : 0 < x) (even : x%2 = 0) :
    ∃ g ∈ spectrum (x+154), x ≤ g := by
  obtain ⟨E,m,free⟩ := impossible_sound (x := x) proof
  exact (ext E m).forces src no pos even free

#print axioms impossible_sound
#print axioms cover_forces


end
end PrimeWindows.Gap.Progression
