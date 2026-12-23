import BranchDrift

namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark
open Calculator.TwinCharge

/-- Unfiltered weights. Their support is a property of n+2. -/
structure Task where
  load : ℕ → ℕ → ℝ
  nonneg : ∀ x n, 0 ≤ load x n
  rough : ∀ x n, 1 < x → 0 < load x n → Raw x n

def clipped (a : Choice) : Task where
  load := fee a
  nonneg := fun _ _ => fee_nn _
  rough := fun _ _ h e => (same_range h e).1

namespace Task
def cost (a : Task) (x : ℕ) := ∑ n ∈ Finset.Icc 0 x, a.load x n * primeTest n
def mean (a : Task) (x : ℕ) (t : ℕ → Tree) :=
  ∑ n ∈ Finset.Icc 0 x, a.load x n * (t n).net density
def bias (a : Task) (x : ℕ) (t : ℕ → Tree) :=
  ∑ n ∈ Finset.Icc 0 x, a.load x n * ((t n).net (hit n) - (t n).net (primeMean (n+2)))

def suitable (a : Task) (x : ℕ) (t : ℕ → Tree) :=
  ∀ n ≤ x, 0 < a.load x n → Valid n (t n)

theorem mean_nn (a : Task) (x : ℕ) (t : ℕ → Tree) : 0 ≤ a.mean x t :=
  sum_nonneg fun i _ => mul_nonneg (a.nonneg ..) ((t i).nn density_good)

theorem bound {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ (a : Task) (t : ℕ → Tree), a.suitable x t →
    a.cost x ≤ (1+ε)*a.mean x t + a.bias x t := by
  filter_upwards [uniform h, eventually_gt_atTop 1] with x e hx
  intro a t g
  unfold cost mean bias
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have i := (mem_Icc.mp hn).2
  rcases (a.nonneg x n).eq_or_lt with u|u
  · rw [← u]
    simp
  have q := g n i u
  have b := e n i (a.rough x n hx u) _ q
  linarith only [mul_le_mul_of_nonneg_left b u.le,
     mul_le_mul_of_nonneg_left (dominate q) u.le]

end Task

theorem clipped_eq (a : Choice) (x : ℕ) :
    (clipped a).cost x = due a x := by
  have eq : (Finset.Icc 0 x).filter Nat.Prime = TwinBins.starts x := by
    ext n
    simp only [TwinBins.starts,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩, fun h => ⟨⟨Nat.zero_le _,h.1.2⟩,h.2⟩⟩
  simp only [Task.cost,clipped,due,primeTest,mul_ite,mul_zero,mul_one,←sum_filter,eq]

#print axioms Task.bound
#print axioms clipped_eq
end
end Calculator.Branch
