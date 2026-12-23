import LadderPair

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
variable {P S : Finset ℕ} {d t : ℕ}

theorem comparison {x u y v a m e : ℝ} {r : ℕ} (py : 0 ≤ y) (pm : 0 ≤ m)
    (z : |x-y*v| = (-1:ℝ)^r * (x-y*v))
    (i : 0 ≤ (-1:ℝ)^r * (u-x)) (j : (-1:ℝ)^r * (a-v) ≤ e) :
    m * |x-y*v| ≤ m * |u-y*a| + m*y*e := by
  have b : (-1:ℝ)^r * (u-y*a) ≤ |u-y*a| := (le_abs_self _).trans_eq
    (by rw [abs_mul,abs_pow];simp)
  rw [z,mul_assoc m y,←mul_add]
  apply mul_le_mul_of_nonneg_left _ pm
  linarith only [b,i,mul_le_mul_of_nonneg_left j py]

theorem single (h : Tail.Good P) (s : S ⊆ P) (c : d.Coprime (modulus P))
    (t X : ℕ) (a : short (P \ S) (t+1) ⊆ (modulus (P \ S)).divisors) :
    loss P X d ≤ (∑ f ∈ short (P \ S) (t+1), loss S X (d*f)) +
      |mu d| * main S X d * Drift.sym (t+1) (P \ S) g := by
  have u := h.sub (sdiff_subset (s:=P) (t:=S))
  obtain ⟨r,l,i,j⟩ := choose_depth u (census P X d - main S X d * V (P \ S)) t
  have v : short (P \ S) r ⊆ short (P \ S) (t+1) := by
    intro f w
    obtain ⟨T,m,rfl⟩ := mem_image.mp w
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨(mem_filter.mp m).1,le_trans (mem_filter.mp m).2 l⟩,rfl⟩
  have e := signed_sum s h c r X (v.trans a)
  rw [←(parts s).1,Nat.coprime_mul_iff_right] at c
  have b := cells u c.1 (v.trans a) S X (u:=parity) (fun _ => by simp [parity,abs_pow])
  rw [model u] at b
  rw [loss,factor s]
  refine (comparison (main_nn (h.sub s) X d) (abs_nonneg _) i e j).trans (add_le_add ?_ le_rfl)
  exact b.trans (sum_le_sum_of_subset_of_nonneg v
    (fun f _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))

#print axioms comparison
#print axioms single
end
end GapTwo.Ladder
