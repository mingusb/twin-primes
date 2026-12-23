import BranchDivisor

namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark
open Calculator.TwinCharge

structure Sieve where
  root : ℕ
  skip : ℕ
  limit : ℕ
  upper : Rule
  lower : ℕ → Rule

def band (n a b : ℕ) :=
  ((range n).filter (fun p => p.Prime ∧ 2 < p ∧ a < p ∧ p ≤ b)).sort (· ≥ ·)
theorem band_mem {p n a b : ℕ} :
    p ∈ band n a b ↔ p < n ∧ p.Prime ∧ 2 < p ∧ a < p ∧ p ≤ b := by
  simp only [band,mem_sort,mem_filter,mem_range]
theorem band_ok (n a b : ℕ) : (band n a b).Nodup := sort_nodup ..

def Sieve.generate (s : Sieve) (n : ℕ) : Tree where
  top := band n (max s.root s.skip) (max (max s.root s.skip) s.limit)
  bridge := band n s.root (max s.root s.skip)
  base := band n 0 s.root
  upper := s.upper
  lower := s.lower

theorem Sieve.clean (s : Sieve) (n : ℕ) : Valid n (s.generate n) := by
  constructor
  · apply (band_ok ..).append
    · apply (band_ok ..).append (band_ok ..)
      rw [List.disjoint_left]
      intro i l r
      exact (not_lt.mpr (band_mem.mp r).2.2.2.2) (band_mem.mp l).2.2.2.1
    · rw [List.disjoint_left]
      intro i l r
      have v := (band_mem.mp l).2.2.2.1
      rcases List.mem_append.mp r with a|a
      · exact (not_lt.mpr (band_mem.mp a).2.2.2.2) v
      · exact (not_lt.mpr ((band_mem.mp a).2.2.2.2.trans (le_max_left ..))) v
  · intro i hi
    simp only [generate,Tree.all,List.mem_append,band_mem] at hi
    rcases hi with a|a|a <;> exact ⟨a.2.1,a.2.2.1,a.1⟩

/-- Linear functional to match against the boxes, independently of
the choice of target residue. -/
def expression (a : Task) (x : ℕ) (q : ℕ → Sieve) (f : ℕ → ℕ → ℝ) :=
  ∑ n ∈ Finset.Icc 0 x, a.load x n * ((q n).generate n).run (f (n+2))

theorem error_eq (a : Task) (x : ℕ) (q : ℕ → Sieve) :
    a.bias x (fun n => (q n).generate n) =
      expression a x q (fun m d => countResidue m d-expected m d) := by
  exact sum_congr rfl fun n _ => congrArg _ (point ((q n).clean n))

def Exact (a : Task) (x : ℕ) (q : ℕ → Sieve) (l : FeePlan x) :=
  ∀ f, expression a x q f = l.totalAt (fun k => sweep k f)

theorem no_boundary {a : Task} {x : ℕ} {q : ℕ → Sieve} {l : FeePlan x} (e : Exact a x q l) :
    boundary a x (fun n => (q n).generate n) l = 0 := by
  unfold boundary
  rw [error_eq,e]
  change max 0 (l.totalAt delta - l.totalAt delta) = 0
  simp

#print axioms Sieve.clean
#print axioms error_eq
#print axioms no_boundary
end
end Calculator.Branch
