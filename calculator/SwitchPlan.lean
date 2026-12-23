import SwitchRange

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


/-- Both clipped charges can use the same interval for a prime factor.
The two charges are allowed to require different sets of boxes. -/
inductive Choice | upper | lower

def fee : Choice → ℕ → ℕ → ℝ
  | .upper, x, i => newFee (TwinCharge.trial x) i
  | .lower, x, i => fee21 x i

def due (a : Choice) (x : ℕ) := ∑ n ∈ TwinBins.starts x, fee a x n

theorem fee_nn (a : Choice) : 0 ≤ fee a x n := by
  cases a
  · exact le_max_left _ _
  · change 0 ≤ fee21 x n
    unfold fee21
    split
    · exact le_max_left _ _
    · exact le_refl (0:ℝ)

theorem same_range {a : Choice} (h : 1 < x) (w : 0 < fee a x n) :
    1/12 ≤ size x (n+2).minFac ∧ size x (n+2).minFac < 1/3 := by
  cases a
  · obtain ⟨l,t⟩ := min_window h w
    exact ⟨by linarith,by linarith⟩
  · exact min_window21 h w

theorem access {a : Choice} (h : 1 < x) (w : 0 < fee a x n)
    (nz : 0 < z) (t : z ≤ 1/100000)
    (d : size x (n+2).minFac ≤ v ∧ v ≤ size x (n+2).minFac+z/2)
    {b : ℝ} (atom : Atom z L) (f : 0 ≤ b) (extra : b ≤ z/2) :
    CanUse (b::L) v (z/40) :=
  locate nz t (same_range h w) d atom f extra

/-- A finite list of signed multiples. The support and the nonnegative
uncovered part are computed, so there is no coverage witness to supply. -/
structure FeePlan (x : ℕ) where
  indices : Finset ℕ
  kern : ℕ → Kernel
  coeff : ℕ → ℝ
  sift : ℕ
  shallow : sift ^ 3 ≤ x

namespace FeePlan
variable (l : FeePlan x)
def pages : Finset ℕ :=
  Icc 1 x ∪ l.indices.biUnion (fun i => (root (l.kern i).R).biUnion (fun r =>
    (l.kern i).M.domain.image fun m => r*m-2))

theorem spans (i : ℕ) (w : i ∈ l.indices) :
    ∀ p ∈ root (l.kern i).R, ∀ m ∈ (l.kern i).M.domain, p*m-2 ∈ l.pages := by
  intro p a m b
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,w,mem_biUnion.mpr
    ⟨p,a,mem_image.mpr ⟨m,b,rfl⟩⟩⟩))

def priceAt (n : ℕ) := ∑ i ∈ l.indices, l.coeff i * localize (l.kern i) n
def target (a : Choice) (n : ℕ) :=
  if n ∈ Icc 1 x then fee a x n * filterAt l.sift n else 0
def unpaid (a : Choice) (n : ℕ) := max 0 (l.target a n-l.priceAt n)
theorem least (a : Choice) (n : ℕ) (r : ℝ) :
    l.unpaid a n ≤ r ↔ 0 ≤ r ∧ l.target a n ≤ r + l.priceAt n := by
  rw [unpaid,max_le_iff,sub_le_iff_le_add]

theorem screened (a : Choice) : due a x ≤ ∑ n ∈ l.pages, l.target a n := by
  have b : Icc 1 x ⊆ l.pages := subset_union_left
  unfold target due TwinBins.starts
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr b,sum_filter]
  refine sum_le_sum fun n _ => ?_
  have z := mul_le_mul_of_nonneg_left (sieve_le l.sift n) (fee_nn a (x:=x) (n:=n))
  simpa only [primeTest,mul_ite,mul_one,mul_zero] using z

def totalAt (f : Kernel → ℝ) := ∑ i ∈ l.indices, l.coeff i * f (l.kern i)
theorem fee_cover (a : Choice) :
    due a x ≤ (∑ n ∈ l.pages, l.unpaid a n) + l.totalAt (fun k => sweep k countResidue) := by
  have m := l.screened a
  apply m.trans
  have h : ∀ n ∈ l.pages, l.target a n ≤ l.unpaid a n + l.priceAt n :=
    fun n _ => ((l.least a n _).mp le_rfl).2
  apply (sum_le_sum h).trans
  unfold priceAt totalAt
  rw [sum_add_distrib,sum_comm (s:=l.pages) (t:=l.indices)]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  rw [← mul_sum,sum_local _ _ (l.spans i hi)]

end FeePlan
#print axioms access
#print axioms FeePlan.least
#print axioms FeePlan.fee_cover

end
end Calculator.Switching
