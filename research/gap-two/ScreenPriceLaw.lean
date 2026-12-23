import ScreenStrideValue

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m N : ℕ} {c : ℝ}
namespace Mix

def capped (a : Mix m) (N : ℕ) (c : ℝ) :=
  ∀ d, 0 < d → d ≤ N → -c ≤ a.atIndex d ∧ a.atIndex d ≤ 0

theorem price_law (a : Mix m) (p : 0 ≤ c) (v : a.capped N c) :
    (N+1:ℝ) ≤ 2*m*(1+c) := by
  simpa only [sub_zero,mul_one,mul_zero,zero_mul,add_zero]
      using a.limit_pair p v

theorem tight (a : Mix m) (p : 0 < c) (v : a.capped N c)
    (h : (N+1:ℝ) = 2*m*(1+c)) :
    frame N a.atIndex = 0 ∧ spareScore a N c 0 = 0 := by
  have k := a.psd N c 0
  simp only [sub_zero,mul_one,mul_zero,zero_mul,add_zero] at k
  have f := a.fejer N
  have w := a.spare_nonneg v
  have z : c*frame N a.atIndex + 2*spareScore a N c 0 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*m from
      mul_pos (by norm_num) (Nat.cast_pos.mpr a.count_pos))
    linarith only [a.energy N,congrArg ((2*m:ℝ)*·) k,congrArg (·*((N:ℝ)+1)) h]
  have g : c*frame N a.atIndex ≤ 0 := by linarith only [z,w]
  exact ⟨le_antisymm (le_of_mul_le_mul_left (by rwa [mul_zero]) p) f,
    le_antisymm (by linarith only [z,mul_nonneg p.le f]) w⟩

theorem tight_points (a : Mix m) (p : 0 < c) (v : a.capped N c)
    (h : (N+1:ℝ) = 2*m*(1+c)) (d : ℕ) (z : 0 < d) (l : d ≤ N) :
    a.atIndex d = 0 ∨ a.atIndex d = -c := by
  have i := (a.tight p v h).2
  unfold spareScore at i
  have r := sum_eq_zero_iff_of_nonneg (s:=range N) (f:=fun j : ℕ =>
    ((N:ℝ)-j)*((0-a.atIndex (j+1))*(a.atIndex (j+1)+c))) (fun j b => by
      have t := mem_range.mp b
      have g := v (j+1) (by omega) t
      exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr t.le))
        (mul_nonneg (sub_nonneg.mpr g.2) (by linarith only [g.1])))
  have u := r.mp i (d-1) (mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel z] at u
  have q : (0:ℝ) < (N:ℝ)-((d-1:ℕ):ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_left q.ne') with g|g
  · left;linarith only [g]
  · right;linarith only [g]

theorem tight_sum (a : Mix m) (e : frame N a.atIndex = 0) :
    (∑ d ∈ range (N+1), a.atIndex d) = 0 := by
  unfold atIndex at e ⊢
  rw [frame_linear N a.weight (fun i => tone (a.angle i))] at e
  have z := (sum_eq_zero_iff_of_nonneg (s:=range m) (f:=fun i =>
    a.weight i * frame N (tone (a.angle i))) (fun i h =>
      mul_nonneg (a.ok i h) (frame_pos N _))).mp e
  rw [sum_comm]
  refine sum_eq_zero fun i l => ?_
  rw [←Finset.mul_sum]
  rcases mul_eq_zero.mp (z i l) with b|b
  · rw [b,zero_mul]
  rw [frame_cos] at b
  have u := squares (N+1) (a.angle i)
  rw [triangle_sum,Nat.cast_succ,b] at u
  have t : ∑ d ∈ range (N+1), tone (a.angle i) d = 0 := by
    unfold tone
    nlinarith only [u,sq_nonneg (∑ d ∈ range (N+1), sin (d*a.angle i))]
  rw [t,mul_zero]
end Mix

#print axioms Mix.price_law
#print axioms Mix.tight
#print axioms Mix.tight_points
#print axioms Mix.tight_sum
end
end GapTwo.Screen
