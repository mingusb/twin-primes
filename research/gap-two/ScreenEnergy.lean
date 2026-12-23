import ScreenFrame

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m : ℕ}

theorem Mix.product_energy (a : Mix m) (N : ℕ) (f : ℕ → ℝ) :
    frame N (fun d => a.atIndex d * f d) =
      ∑ i ∈ range m, a.weight i * frame N (fun d => tone (a.angle i) d * f d) := by
  rw [← frame_linear N a.weight (fun i d => tone (a.angle i) d * f d)]
  congr 1
  funext d
  rw [Mix.atIndex,sum_mul]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem Mix.tone_floor (a : Mix m) (N : ℕ) (i : ℕ) (h : i ∈ range m) :
    a.weight i * (N+1:ℝ)^2 ≤ 2 * frame N (fun d => a.atIndex d * tone (a.angle i) d) := by
  rw [a.product_energy,Finset.mul_sum]
  refine le_trans ?_ (single_le_sum (a:=i) (fun j b => ?_) h)
  · rw [mul_left_comm,frame_prod,sub_self,frame_top]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (frame_pos _ _)) (a.ok i h)
  · rw [mul_left_comm,frame_prod]
    exact mul_nonneg (a.ok j b) (add_nonneg (frame_pos _ _) (frame_pos _ _))

theorem Mix.energy (a : Mix m) (N : ℕ) :
    (N+1:ℝ)^2 ≤ 2 * m * frame N (fun d => a.atIndex d ^ 2) := by
  have s := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ)) a.weight
  simp only [one_mul,a.unit,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at s
  have i := mul_le_mul_of_nonneg_right s (sq_nonneg ((N:ℝ)+1))
  rw [one_mul,mul_assoc,sum_mul] at i
  have e : frame N (fun d => a.atIndex d ^ 2) =
      ∑ i ∈ range m, a.weight i * frame N (fun d => a.atIndex d * tone (a.angle i) d) := by
    simpa only [sq,mul_comm] using a.product_energy N a.atIndex
  rw [e,mul_comm (2:ℝ),mul_assoc,Finset.mul_sum (a:=(2:ℝ))]
  refine i.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j h => ?_) (Nat.cast_nonneg _))
  rw [sq,mul_assoc,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (a.tone_floor N j h) (a.ok j h)

#print axioms Mix.product_energy
#print axioms Mix.tone_floor
#print axioms Mix.energy
end
end GapTwo.Screen
