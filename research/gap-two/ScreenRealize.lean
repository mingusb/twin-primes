import ScreenRange

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- A histogram realizing a path. Put the loss on step i in the
bin 2^i, and the final survivors in bin zero. -/
def realize (g : ℕ → ℕ) (t d : ℕ) :=
  (if d=0 then g t else 0) + ∑ i ∈ range t, if d=2^i then g i - g (i+1) else 0

variable {s : Span} {b : ℕ → Span} {n t j : ℕ} {g : ℕ → ℕ}

theorem realize_sum (x : 0 < n) (k : t ≤ Nat.clog 2 n) (j : ℕ) (g : ℕ → ℕ) :
    bucket n (2^j) (realize g t) =
      g t + ∑ i ∈ Ico j t, (g i - g (i+1)) := by
  have y : (range t).filter (j ≤ ·) = Ico j t := by
    ext i
    simp [and_comm]
  rw [bucket,←sum_filter]
  simp only [realize,sum_add_distrib]
  rw [sum_comm (s:= (range n).filter (fun d => 2^j ∣ d)),←y,sum_filter (j ≤ ·)]
  congr 1
  · simp [x]
  apply sum_congr rfl
  intro i m
  have d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp ((mem_range.mp m).trans_le k)
  simp [Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2),d]

theorem realize_path (x : 0 < n) (k : t ≤ Nat.clog 2 n) (a : path s b t g)
    (i : j ≤ t) : bucket n (2^j) (realize g t) = g j := by
  rw [realize_sum x k]
  have h : (∑ u ∈ Ico j t, ((g u - g (u+1):ℕ):ℤ)) = (g j:ℤ)-g t := by
    have v := sum_Ico_sub (fun r => (g r:ℤ)) i
    rw [←neg_sub (g t:ℤ),←v,←sum_neg_distrib]
    exact sum_congr rfl fun u m => by rw [neg_sub,Int.natCast_sub (a.2 u (mem_Ico.mp m).2).1]
  rw [←Nat.cast_sum] at h
  omega

theorem split_le (n h : ℕ) (c : ℕ → ℕ) : bucket n (2*h) c ≤ bucket n h c := by
  unfold bucket
  refine sum_le_sum fun i _ => ?_
  split
  next d => rw [if_pos ((dvd_mul_left _ _).trans d)]
  exact Nat.zero_le _

#print axioms realize_sum
#print axioms realize_path
#print axioms split_le
end
end GapTwo.Screen
