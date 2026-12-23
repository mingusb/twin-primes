import LadderProduct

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
variable {P S A : Finset ℕ} {D z r : ℕ} {β L C U : ℝ}

theorem increase (h : Tail.Good P) (s : S ⊆ P)
    (w : 1 ≤ β * V (P \ S)) (A : Finset ℕ) (X : ℕ) :
    base S A X ≤ β * base P A X := by
  rw [base_factor s,mul_left_comm]
  exact le_mul_of_one_le_right (base_nn (h.sub s) A X) w

theorem descend (h : Tail.Good P) (s : S ⊆ P) (a : A ⊆ outer (modulus P) D)
    (l : ∀ q ∈ P, q ≤ z) (v : 1 ≤ z) (p : 0 < r) (X : ℕ)
    (b : 0 < β) (w : 1 ≤ β * V (P \ S)) (j : log β ≤ L) :
    slide P S A r ⊆ outer (modulus S) (D*z^r) ∧
    base S (slide P S A r) X ≤ β^2 * base P A X ∧
    bill P A X ≤ bill S (slide P S A r) X + base P A X * (β * term L r) := by
  obtain ⟨u,i,y⟩ := band h s a l v p X
  have k := h.sub (sdiff_subset (s:=P) (t:=S))
  have q := increase h s w A X
  refine ⟨u,?_,y.trans (add_le_add le_rfl ?_)⟩
  · rw [i,sq,mul_assoc,mul_comm β (β * base P A X)]
    exact (mul_le_mul_of_nonneg_left (available k b w r) (base_nn (h.sub s) A X)).trans (mul_le_mul_of_nonneg_right q b.le)
  · rw [←mul_assoc,mul_comm (base P A X)]
    exact mul_le_mul q (omitted k b w j r)
      (sum_nonneg fun _ i => gnn k (mem_powersetCard.mp i).1)
      (mul_nonneg b.le (base_nn h _ _))

theorem stitch {x y u v β z a a' : ℝ} (p : 0 ≤ u) (e : 0 ≤ a')
    (i : x ≤ y + u*z) (j : v ≤ β^2 * u) (t : y ≤ U + v*a')
    (r : z + β^2 * a' ≤ a) : x ≤ U + u*a := by
  linarith only [i,t,mul_le_mul_of_nonneg_right j e,mul_le_mul_of_nonneg_left r p]

#print axioms increase
#print axioms descend
#print axioms stitch
end
end GapTwo.Ladder
