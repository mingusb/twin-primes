module
public import ConductorLocal

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

open scoped Classical
def blocks (N : ℕ) := (range N).filter fun l => Nat.Prime l ∧ 2 < l
def factors (d : ℕ) := d.primeFactors.filter (fun l => 2 < l)
def value (f : ℕ → ℝ) (d : ℕ) := ∏ l ∈ factors d, f l
def uniform (l : ℕ) : ℝ := 1/kappa l
def factorsOf (d : ℕ) := Squarefree d ∧ Nat.Coprime d 210

theorem dpos {d : ℕ} (h : factorsOf d) : 0 < d := Nat.pos_of_ne_zero h.1.ne_zero

theorem facts {l d : ℕ} (hl : l ∈ factors d) :
    Nat.Prime l ∧ 2 < l ∧ l ≤ d ∧ l ∣ d := by
  obtain ⟨a,b⟩ := mem_filter.mp hl
  obtain ⟨p,c,n⟩ := Nat.mem_primeFactors.mp a
  exact ⟨p,b,Nat.le_of_dvd (Nat.pos_of_ne_zero n) c,c⟩

theorem expand (p q : ℕ) {d N : ℕ} (hd : 0 < d) (hx : d < N) :
    value (ratio p q) d = ∏ l ∈ blocks N, mainEntry p q l d := by
  have s : factors d ⊆ blocks N := by
    intro l h
    obtain ⟨a,b,c,_⟩ := facts h
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt c hx),a,b⟩
  have eq : ∏ l ∈ factors d, ratio p q l = ∏ l ∈ factors d, mainEntry p q l d :=
    prod_congr rfl (fun i hi => by rw [mainEntry,ite_eq_left (facts hi).2.2.2])
  refine eq.trans (prod_subset s (fun l hl h => ?_))
  obtain ⟨_,a,b⟩ := mem_filter.mp hl
  have ne : ¬l ∣ d := fun hh => h (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨a,hh,hd.ne'⟩,b⟩)
  exact ite_eq_right ne

theorem absval (d : ℕ) {f : ℕ → ℝ} (h : ∀ l : ℕ, 2 < l → |f l| ≤ 1) :
    |value f d| ≤ 1 := by
  unfold value
  rw [abs_prod]
  have z := Finset.prod_le_prod₀ (fun i (_:i ∈ factors d) => abs_nonneg (f i))
    (fun l a => h l (facts a).2.1)
  simpa using z

theorem size (l : ℕ) (h : 2 < l) : |uniform l| ≤ 1 := by
  unfold uniform
  rw [abs_of_nonneg (unit h).1]
  exact (unit h).2

theorem close {p q d : ℕ} (a : Nat.Prime p) (b : Nat.Prime q)
    (x : d < p) (y : d < q) :
    value (ratio p q) d = value uniform d := by
  refine prod_congr rfl fun l h => ?_
  obtain ⟨e,_,z,_⟩ := facts h
  exact at_prime a b e (z.trans_lt x) (z.trans_lt y)

#print axioms expand
#print axioms close
end
end PrimeWindows.Brun.Pole.Gu
