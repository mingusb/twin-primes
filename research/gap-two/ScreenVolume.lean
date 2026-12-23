import ScreenModel

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (g V W)
variable {P S : Finset ℕ} {D X a : ℕ}

theorem cover (h : Tail.Good S) (D : ℕ) (P : Finset ℕ) :
    V S * mass D P ≤ mass D (S ∪ P) := by
  induction S using Finset.induction_on with
  | empty => simp [V]
  | @insert q S m ih =>
    have i := h q (mem_insert_self _ _)
    rw [V,prod_insert m,mul_assoc,insert_union]
    exact (mul_le_mul_of_nonneg_left (ih (h.sub (subset_insert _ _)))
      (sub_nonneg.mpr (Barrier.g_pos i.1).2.1)).trans (one_step i.2 _ _)

theorem full (l : D ≤ X) : mass D (Barrier.head X) ≤ 1 := by
  have b : free D (Barrier.head X) ⊆ {1} := by
    intro d i
    rw [mem_singleton]
    by_contra m
    obtain ⟨u,h⟩ := mem_filter.mp i
    obtain ⟨p,t,o⟩ := odds_iff.mp u
    have v := Nat.minFac_prime m
    have r := o.of_dvd_nat (Nat.minFac_dvd d)
    have e : 3 ≤ d.minFac := by
      have := v.two_le
      obtain ⟨k,z⟩ := r
      omega
    have g := (Nat.le_of_dvd p (Nat.minFac_dvd d)).trans (t.trans l)
    exact h d.minFac ((Barrier.head_iff (by positivity)).mpr
      ⟨e,Nat.cast_le.mpr g,v⟩) (Nat.minFac_dvd d)
  exact (sum_le_sum_of_subset_of_nonneg (f:=wt) b (fun n _ _ => pos n)).trans_eq
    (by rw [sum_singleton,one])

theorem spare (h : Tail.Good P) (l : D ≤ X) (s : P ⊆ Barrier.head X) :
    V (Barrier.head X \ P) * volume (modulus P) D ≤ 1 := by
  have i : outer (modulus P) D = free D P := by
    ext d
    simp only [outer,free,mem_filter,allowed h,Tail.hit,filter_eq_empty_iff]
  have w := cover ((Thin.good (by positivity : 0 ≤ (X:ℝ))).sub
    (sdiff_subset (s:=Barrier.head X) (t:=P))) D P
  rw [sdiff_union_of_subset s] at w
  rw [volume,i]
  exact w.trans (full l)

theorem nonneg (Q D : ℕ) : 0 ≤ volume Q D := sum_nonneg fun d _ => pos d

theorem v01 (h : Tail.Good P) : 0 ≤ V P ∧ V P ≤ 1 :=
  ⟨Barrier.V_pos (fun q i => (h q i).1),prod_le_one
    (fun q i => sub_nonneg.mpr (Barrier.g_pos (h q i).1).2.1)
    (fun q i => sub_le_self _ (Barrier.g_pos (h q i).1).1)⟩

#print axioms cover
#print axioms full
#print axioms spare
#print axioms v01
end
end GapTwo.Screen
