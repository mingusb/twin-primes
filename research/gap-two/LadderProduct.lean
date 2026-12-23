import LadderBand

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

open Strip.Survivor.Barrier (g)
variable {F : Finset ℕ} {β L : ℝ}

theorem margin (h : Tail.Good F) (r : ℕ) :
    V F * center (short F r) unitWeight ≤ 1 := by
  have b := supply h 1
  rw [pow_one] at b
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (v01 h).1) b
  rw [short,combos,center,sum_image (fun _ i _ j e => Tail.distinct h
    (mem_filter.mp i).1 (mem_filter.mp j).1 e)]
  simp only [grow,Nat.cast_one,one_mul,prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun S : Finset ℕ => S.card ≤ r) F.powerset) ?_)
  · refine sum_le_sum fun S i => ?_
    rw [unitWeight,one_mul,coeff (h.sub (mem_powerset.mp (mem_filter.mp i).1))]
  · exact fun _ i _ => gnn h (mem_powerset.mp i)

theorem available (h : Tail.Good F) (p : 0 < β) (a : 1 ≤ β * V F) (r : ℕ) :
    center (short F r) unitWeight ≤ β := by
  have v := pos_of_mul_pos_right (zero_lt_one.trans_le a) p.le
  exact le_of_mul_le_mul_left ((margin h r).trans (a.trans_eq (mul_comm _ _))) v

theorem sum_g (h : Tail.Good F) (p : 0 < β) (a : 1 ≤ β * V F) :
    Drift.center F ≤ log β := by
  have v := pos_of_mul_pos_right (zero_lt_one.trans_le a) p.le
  have t := log_le_log zero_lt_one a
  rw [log_one,log_mul p.ne' v.ne',V,log_prod (fun q m =>
    (sub_pos.mpr (Cof.g_lt (h q m).1)).ne')] at t
  have u : (∑ q ∈ F, log (1 - g q)) ≤ -Drift.center F := by
    rw [Drift.center,←sum_neg_distrib]
    refine sum_le_sum fun q m => ?_
    linarith only [log_le_sub_one_of_pos (sub_pos.mpr (Cof.g_lt (h q m).1))]
  linarith only [t,u]

def term (L : ℝ) (r : ℕ) := L^r / r.factorial

theorem omitted (h : Tail.Good F) (p : 0 < β) (a : 1 ≤ β * V F)
    (l : log β ≤ L) (r : ℕ) :
    Drift.sym r F g ≤ term L r := by
  have u : 0 ≤ Drift.center F := sum_nonneg fun q i => (Barrier.g_pos (h q i).1).1
  rw [term,le_div_iff₀ (by positivity),mul_comm]
  exact (moments h r).trans (pow_le_pow_left₀ u ((sum_g h p a).trans l) _)

#print axioms margin
#print axioms available
#print axioms sum_g
#print axioms omitted
end
end GapTwo.Ladder
