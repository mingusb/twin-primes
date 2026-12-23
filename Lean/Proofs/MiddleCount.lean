module
public import MiddleDivisor
public import UniformMass

@[expose] public section


/-! Sum the four classes, retaining the exact multiplicative
order of a divisor in the last one. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open ShiftTransfer SieveKit

theorem raw {A N j H : ℕ} (ha : 1 < A) (asz : A ≤ 2^j)
    (size : N ≤ 2^j) (hp : 0 < H) (hn : H ≤ N) :
    ((rejects A N).card:ℝ) ≤ (2*(j:ℝ)+2)*N/H + (smallPart A N H).card +
      N * ∑ d ∈ middleSet A N H, 1 / (period A d:ℝ) * (1 / (d:ℝ)) := by
  have ne := card_le_card (place ha size hp hn)
  have a : (rejects A N).card ≤
      (j*N/H + (j+1)*N/H) + ((smallPart A N H).card + ∑ d ∈ middleSet A N H, (N/(d*period A d) + 1)) := by
    apply ne.trans
    apply (card_union_le ..).trans
    apply add_le_add
    · apply (card_union_le ..).trans
      exact add_le_add ((Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact short_sum asz hp))
        ((Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact long_sum A N H j))
    · apply (card_union_le ..).trans
      refine Nat.add_le_add le_rfl ?_
      apply card_biUnion_le.trans
      exact sum_le_sum fun d hd =>
        col_cost (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2.2.1
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at a
  have c : (middleSet A N H).card ≤ N/H := by
    apply (card_filter_le (Icc 1 (N/H)) _).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  have b : (rejects A N).card ≤ (j*N/H + (j+1)*N/H) +
      ((smallPart A N H).card + ((∑ d ∈ middleSet A N H, N/(d*period A d)) + N/H)) := by omega
  apply (Nat.cast_le.mpr b).trans
  simp only [Nat.cast_add,Nat.cast_sum]
  have r : (∑ d ∈ middleSet A N H, ((N/(d*period A d):ℕ):ℝ)) ≤
      N * ∑ d ∈ middleSet A N H, 1 / (period A d:ℝ) * (1 / (d:ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun d _ => Nat.cast_div_le.trans ?_
    rw [Nat.cast_mul]
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev,one_mul])
  have t : (↑((j+1)*N/H):ℝ) ≤ (↑j+1)*(N:ℝ)/H := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_div_le (α:=ℝ) (m:=(j+1)*N) (n:=H))
  have v : (↑(j*N/H):ℝ) ≤ (j:ℝ)*N/H := by
    simpa only [Nat.cast_mul] using (Nat.cast_div_le (α:=ℝ) (m:=j*N) (n:=H))
  have y := Nat.cast_div_le (α:=ℝ) (m:=N) (n:=H)
  simp only [div_eq_mul_inv] at t y v ⊢
  simp only [div_eq_mul_inv] at r
  linarith only [r,t,y,v]

theorem enough_logs {N : ℕ} {Y : ℝ} (hy : 1 ≤ Y) (eq : (N:ℝ) = exp Y) :
    ∑ m ∈ Icc 1 N, 1 / (m:ℝ) ≤ 3*Y := by
  have yp : 0 < Y := by linarith
  have p := powers (by positivity : 0 < 1/Y) ((div_le_one yp).mpr hy) N
  rw [eq,rpow_def_of_pos (exp_pos Y),log_exp,mul_one_div_cancel yp.ne',
    div_mul_eq_mul_div,one_mul] at p
  apply le_trans _ ((div_le_iff₀ yp).mp (p.trans (exp_one_lt_three.le)))
  refine sum_le_sum fun m hm => ?_
  have le : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (mem_Icc.mp hm).1
  rw [one_div,← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le le (by linarith [show 0 < 1/Y by positivity])

end
end SingleBase.Pom
