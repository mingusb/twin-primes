module
public import SwitchKernel

@[expose] public section


namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

/-! A pointwise certificate can be checked separately from estimating
any of the sums over residue classes. Signs are unrestricted. -/

def localize (k : Kernel) (n : ℕ) :=
  sweep k (fun m d => if m-2=n then countResidue m d else 0)

theorem sum_local (k : Kernel) (V : Finset ℕ)
    (p : ∀ r ∈ root k.R, ∀ m ∈ k.M.domain, r*m-2 ∈ V) :
    (∑ n ∈ V, localize k n) = sweep k countResidue := by
  unfold localize sweep
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  simp only [← mul_sum,sum_ite_eq,ite_eq_left (p r hr m hm)]

def billAt (a : Demand) (x n : ℕ) :=
  countTest x a (fun m => if m=n then 1 else 0)

theorem decomposition (a : Demand) (f : ℕ → ℝ) (x : ℕ) (V : Finset ℕ)
    (p : Icc 0 x ⊆ V) :
    ∑ n ∈ V, billAt a x n * f n = countTest x a f := by
  cases a with
  | moved =>
    simp only [billAt,countTest,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have hv : n ∈ V := p (mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hn).2⟩)
    simp [ite_mul,hv]
  | row w _ =>
    simp only [billAt,countTest,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ⟨r,s,q⟩ h => ?_
    have z : r*s*q ≤ x+2 := (mem_filter.mp h).2.2.2.2.2.2.1
    have v : r*s*q-2 ∈ V := p (mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩)
    rw [sum_eq_single_of_mem _ v]
    · simp [plus]
    · intro u _ h
      simp [plus,Ne.symm h]

structure Ledger (a : Demand) (x : ℕ) where
  pages : Finset ℕ
  mem : Icc 0 x ⊆ pages
  ix : Finset ℕ
  kernel : ℕ → Kernel
  scalar : ℕ → ℝ
  positive : ∀ i ∈ ix, 0 ≤ scalar i
  allPages : ∀ i ∈ ix, ∀ p ∈ root (kernel i).R, ∀ m ∈ (kernel i).M.domain, p*m-2 ∈ pages
  cut : ℕ
  shallow : cut^3 ≤ x
  tail : ℕ → ℝ
  covers : ∀ n ∈ pages, billAt a x n * filterAt cut n ≤
    tail n + ∑ i ∈ ix, scalar i * localize (kernel i) n

variable {a : Demand}

def Ledger.applyTo (l : Ledger a x) (f : Kernel → ℝ) :=
  ∑ i ∈ l.ix, l.scalar i * f (l.kernel i)

theorem pointwise (l : Ledger a x) :
    actual x a ≤ (∑ n ∈ l.pages, l.tail n) + l.applyTo (fun k => sweep k countResidue) := by
  apply (majorant x a l.cut).trans
  rw [← decomposition a _ x l.pages l.mem]
  apply (sum_le_sum l.covers).trans
  rw [sum_add_distrib,sum_comm (s:=l.pages) (t:=l.ix)]
  refine add_le_add le_rfl (sum_le_sum fun i h => ?_)
  rw [← mul_sum,sum_local _ _ (l.allPages i h)]

#print axioms sum_local
#print axioms decomposition
#print axioms pointwise

end
end Calculator.Switching
