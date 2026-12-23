import ScreenEnergy

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m N : ℕ} {b c : ℝ}

/-- Sum of the slacks in (b-f)(f+c) ≥ 0, with multiplicities. -/
def spareScore {m : ℕ} (a : Mix m) (N : ℕ) (c b : ℝ) :=
  ∑ i ∈ range N, ((N:ℝ)-i)*((b-a.atIndex (i+1))*(a.atIndex (i+1)+c))

theorem Mix.psd (a : Mix m) (N : ℕ) (c b : ℝ) :
    frame N (fun d => a.atIndex d^2) + (c-b)*frame N a.atIndex + 2*spareScore a N c b =
      ((1+c)*(1-b)+c*b*(N+1))*(N+1:ℝ) := by
  have i : ∑ j ∈ range N, ((N:ℝ)-j)*(a.atIndex (j+1)^2) +
      (c-b)*(∑ j ∈ range N, ((N:ℝ)-j)*a.atIndex (j+1)) + spareScore a N c b =
          c*b*triangle N 0 := by
    rw [spareScore,triangle,Finset.mul_sum,←sum_add_distrib,
      ←sum_add_distrib,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_zero,cos_zero]
    ring
  rw [frame,frame,a.first]
  linarith only [i,congrArg (c*b*·) (peak N)]

theorem Mix.spare_nonneg (a : Mix m)
    (v : ∀ d, 0 < d → d ≤ N → -c ≤ a.atIndex d ∧ a.atIndex d ≤ b) :
    0 ≤ spareScore a N c b := by
  refine sum_nonneg fun i e => ?_
  have t := mem_range.mp e
  have u := v _ (Nat.succ_pos i) t
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr t.le))
    (mul_nonneg (sub_nonneg.mpr u.2) (by linarith only [u.1]))

/-- The degree-two spherical code bound for the orbit of a cosine mix,
with the remainder retained for the equality case. -/
theorem Mix.packing (a : Mix m) (t : b ≤ c) (N : ℕ) :
    (N+1:ℝ)^2 + 4*m*spareScore a N c b ≤
      2*m*((1+c)*(1-b)+c*b*(N+1))*(N+1:ℝ) := by
  have h := mul_nonneg (sub_nonneg.mpr t) (a.fejer N)
  have p := a.psd N c b
  linarith only [a.energy N,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h,
    congrArg ((m:ℝ)*·) p]

theorem Mix.limit_pair (a : Mix m) (t : b ≤ c)
    (v : ∀ d, 0 < d → d ≤ N → -c ≤ a.atIndex d ∧ a.atIndex d ≤ b) :
    (N+1:ℝ) ≤ 2*m*((1+c)*(1-b)+c*b*(N+1)) := by
  have i := (le_add_of_nonneg_right (mul_nonneg
    (by positivity : (0:ℝ) ≤ 4*m) (a.spare_nonneg v))).trans (a.packing t N)
  rw [sq] at i
  exact le_of_mul_le_mul_right i (by positivity)

#print axioms Mix.psd
#print axioms Mix.spare_nonneg
#print axioms Mix.packing
#print axioms Mix.limit_pair
end
end GapTwo.Screen
