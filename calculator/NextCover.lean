import LastCount

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Next
variable {A B D S : Finset ℕ} {L N : ℕ}

/-- For a short list of forbidden differences one of three searches works.
The third search tries every replacement for the last greedy choice. -/
theorem three_exits (zero : 0 ∈ D) (n : 31200 < N)
    (short : 600*D.card ≤ 47*N ∨ (N=71428 ∧ D.card≤5596))
    (cA : range (7*N) ⊆ sums A D)
    (cB : (range (7*N)).filter (fun i : ℕ => (i:Z) ≠ 0) ⊆ sums B D) :
    91 ≤ A.card ∨ 79 ≤ B.card ∨
    (∃ ne : A.Nonempty, A.card = 90 ∧
      (let C := range (7*N) \ sums (A.erase (A.max' ne)) D
       ∃ i ∈ C, ∃ j ∈ C, i<j ∧ j-i ∉ D)) := by
  by_contra! bad
  have s (r : Z) : N ≤ ways A D r := lower fun _ m _ => cA m
  have t (r : Z) (g : r ≠ 0) : N ≤ ways B D r := lower fun _ m e =>
    cB (mem_filter.mpr ⟨m,e.symm ▸ g⟩)
  have p := bad.1
  have q := bad.2.1
  have l := Last.marked (G:=D.card-1) zero (by omega) (by omega : A.card ≤ 90)
    (by omega : B.card ≤ 78) s t (by
      intro ne m _ i hi j hj h
      by_contra v
      exact bad.2.2 ne m ⟨i,hi,j,hj,h,v⟩)
  have h := l.1.2.2 n
  have g := l.2
  have u := card_pos.mpr (show D.Nonempty from ⟨0,zero⟩)
  omega

theorem extend {i j : ℕ} (sub : A ⊆ range (7*N)) (avoid : ¬ Meets (· ∈ D) A)
    (cov : range (7*N) ⊆ sums A D) (ne : A.Nonempty) (size : A.card=90)
    (u : i ∈ range (7*N) \ sums (A.erase (A.max' ne)) D)
    (w : j ∈ range (7*N) \ sums (A.erase (A.max' ne)) D)
    (ij : i < j) (no : j-i ∉ D) :
    let T := insert j (insert i (A.erase (A.max' ne)))
    T ⊆ range (7*N) ∧ T.card = 91 ∧ ¬ Meets (· ∈ D) T := by
  obtain ⟨si,di⟩ := mem_sdiff.mp u
  obtain ⟨sj,dj⟩ := mem_sdiff.mp w
  let P := A.erase (A.max' ne)
  have a := Last.fresh ne cov si di
  have b := Last.fresh ne cov sj dj
  have g (y : ℕ) (m : y ∈ insert i P) : y < j :=
    (mem_insert.mp m).elim (fun e => e ▸ ij) (b y)
  have v : j ∉ sums (insert i P) D := by
    intro p
    obtain ⟨⟨y,d⟩,s,e⟩ := mem_image.mp p
    obtain ⟨k,t⟩ := mem_product.mp s
    change y+d=j at e
    change y ∈ insert i P at k
    rcases mem_insert.mp k with rfl|k
    · exact no (by rw [show j-y=d by omega]; exact t)
    exact dj (mem_image.mpr ⟨(y,d),mem_product.mpr ⟨k,t⟩,e⟩)
  refine ⟨insert_subset sj (insert_subset si ((erase_subset ..).trans sub)),?_,?_⟩
  · rw [card_insert_of_notMem (fun h => lt_irrefl _ (g j h)),
        card_insert_of_notMem (fun h => lt_irrefl _ (a i h)),
        card_erase_of_mem (max'_mem _ _), size]
  exact Last.add_one (Last.add_one (fun e => avoid (e.enlarge (erase_subset ..))) i a di) j g v

#print axioms three_exits
#print axioms extend

end Next

end
end PrimeWindows.Gap.Extract.Modular
