module
public import ForceBlend

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}

def base (R : Finset ℕ) (F : ℕ → ℕ → Site H) (p : ℕ) :=
  R.filter (fun i => F i p = none)
def away (x p : ℕ) (F : ℕ → ℕ → Site H) (i j : ℕ) :=
  ∀ q ∈ allPrimes x, q ≠ p → F i q = F j q
def Down (x p : ℕ) (R : Finset ℕ) (F : ℕ → ℕ → Site H) :=
  ∀ i ∈ R, ∃ j ∈ base R F p, away x p F i j
def group (x p : ℕ) (R : Finset ℕ) (F : ℕ → ℕ → Site H) (j : ℕ) :=
  R.filter fun i => away x p F i j


theorem base_unique (v : Visible (allPrimes x) R F)
    {i j k : ℕ} (b : j ∈ base R F p) (c : k ∈ base R F p)
    (m : away x p F i j) (n : away x p F i k) : j = k := by
  obtain ⟨r,h⟩ := mem_filter.mp b
  obtain ⟨s,g⟩ := mem_filter.mp c
  apply v j r k s
  intro q hq
  by_cases e : q = p
  · subst q
    exact h.trans g.symm
  exact (m q hq e).symm.trans (n q hq e)

theorem sum_groups (v : Visible (allPrimes x) R F) (w : Down x p R F) (f : Vec) :
    (∑ i ∈ R, f i) = ∑ j ∈ base R F p, ∑ i ∈ group x p R F j, f i := by
  unfold group
  simp only [sum_filter]
  rw [sum_comm (s:=base R F p)]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨j,m,n⟩ := w i hi
  rw [sum_eq_single_of_mem j m,ite_eq_left n]
  intro k hk e
  exact ite_eq_right (fun b => e (base_unique v hk m b n))

def entry (x p : ℕ) (R : Finset ℕ) (F : ℕ → ℕ → Site H)
    (f : Vec) (j : ℕ) (s : Site H) :=
  ∑ i ∈ group x p R F j with F i p = s, f i

theorem unique_insert (v : Visible (allPrimes x) R F) {j i k : ℕ}
    (m : i ∈ group x p R F j) (t : k ∈ group x p R F j) (s : F i p = F k p) :
    i = k := by
  obtain ⟨hi,u⟩ := mem_filter.mp m
  obtain ⟨hk,l⟩ := mem_filter.mp t
  apply v i hi k hk
  intro q hq
  by_cases e : q=p
  · exact e.symm ▸ s
  exact (u q hq e).trans (l q hq e).symm

theorem entry_bound (v : Visible (allPrimes x) R F)
    {f : Vec} (z : ∀ i ∈ R, |f i| ≤ K) (k : 0 ≤ K) (j p : ℕ) (s : Site H) :
    |entry x p R F f j s| ≤ K := by
  let U := (group x p R F j).filter fun i => F i p = s
  by_cases h : U.Nonempty
  · obtain ⟨i,hi⟩ := h
    change |∑ i ∈ U, f i| ≤ K
    rw [sum_eq_single_of_mem i hi]
    · exact z i (mem_filter.mp (mem_filter.mp hi).1).1
    · intro a b e
      exact (e (unique_insert v (mem_filter.mp b).1 (mem_filter.mp hi).1
        ((mem_filter.mp b).2.trans (mem_filter.mp hi).2.symm))).elim
  · change |∑ i ∈ U, f i| ≤ K
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,abs_zero]
    exact k

theorem entry_base (v : Visible (allPrimes x) R F) (f : Vec)
    {j : ℕ} (t : j ∈ base R F p) :
    entry x p R F f j none = f j := by
  obtain ⟨hj,z⟩ := mem_filter.mp t
  have g : j ∈ group x p R F j := mem_filter.mpr ⟨hj,fun _ _ _ => rfl⟩
  unfold entry
  apply sum_eq_single_of_mem j (mem_filter.mpr ⟨g,z⟩)
  intro a b e
  exact (e (unique_insert v (mem_filter.mp b).1 g ((mem_filter.mp b).2.trans z.symm))).elim
#print axioms sum_groups
#print axioms entry_base

end
end PrimeWindows.Gap.Frequency
