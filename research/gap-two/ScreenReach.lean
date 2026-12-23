import ScreenPacking

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m N : ℕ}

def Mix.blank (a : Mix m) (N : ℕ) := ∀ d, 0 < d → d ≤ N → a.atIndex d ≤ 0

theorem Mix.count_pos (a : Mix m) : 0 < m := by
  have v := a.unit
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at v

theorem Mix.blank_limit (a : Mix m) (h : a.blank N) : N+1 ≤ 4*m := by
  have v := a.limit_pair zero_le_one (fun d p l => ⟨(a.limits d).1,h d p l⟩)
  have w : (N+1:ℝ) ≤ 4*m := by linarith only [v]
  exact_mod_cast w

theorem Mix.positive_by (a : Mix m) :
    ∃ d, 0 < d ∧ d ≤ 4*m ∧ 1/((2:ℝ)*m*(4*m-1)) ≤ a.atIndex d := by
  have p := a.count_pos
  obtain ⟨t,u,v⟩ := Finset.exists_max_image (Icc 1 (4*m)) a.atIndex
    (nonempty_Icc.mpr (by omega))
  obtain ⟨i,j⟩ := mem_Icc.mp u
  refine ⟨t,i,j,?_⟩
  have r := a.limit_pair (N:=4*m) (a.limits t).2
    (fun d p l => ⟨(a.limits d).1,v _ (mem_Icc.mpr ⟨p,l⟩)⟩)
  push_cast at r
  have b : (1:ℝ) ≤ m := Nat.one_le_cast.mpr p
  rw [div_le_iff₀ (mul_pos (by positivity) (by linarith : (0:ℝ) < 4*m-1))]
  linarith only [r]

theorem Mix.no_waste (a : Mix m) (h : a.blank (4*m-1)) :
    spareScore a (4*m-1) 1 0 = 0 := by
  have p := a.count_pos
  have u := a.spare_nonneg (N:=4*m-1) (c:=1) (b:=0)
    (fun d v t => ⟨(a.limits d).1,h d v t⟩)
  have i := a.packing zero_le_one (4*m-1)
  rw [Nat.cast_sub (by omega)] at i
  push_cast at i
  apply le_antisymm _ u
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr p : (0:ℝ)<m)
  linarith only [i]

theorem Mix.binary (a : Mix m) (h : a.blank (4*m-1)) (d : ℕ) (p : 0 < d) (v : d ≤ 4*m-1) :
    a.atIndex d = 0 ∨ a.atIndex d = -1 := by
  have i := a.no_waste h
  unfold spareScore at i
  have r := sum_eq_zero_iff_of_nonneg (s:=range (4*m-1)) (f:=fun j : ℕ =>
    (((4*m-1:ℕ):ℝ)-j)*((0-a.atIndex (j+1))*(a.atIndex (j+1)+1))) (fun j l => by
      have b := mem_range.mp l
      exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr b.le))
        (mul_nonneg (sub_nonneg.mpr (h _ (Nat.succ_pos j) b)) (by linarith only [(a.limits (j+1)).1])))
  have u := r.mp i (d-1) (mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel p] at u
  have q : (0:ℝ) < ((4*m-1:ℕ):ℝ)-((d-1:ℕ):ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_left q.ne') with z|z
  · left;linarith only [z]
  · right;linarith only [z]

#print axioms Mix.blank_limit
#print axioms Mix.positive_by
#print axioms Mix.no_waste
#print axioms Mix.binary
end
end GapTwo.Screen
