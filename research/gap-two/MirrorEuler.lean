import MirrorTelescope

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

open MathlibNt.SieveTheory.SingularSeries

def partialC (D : ℕ) := factor (Barrier.head D)

theorem euler (D : ℕ) : partialC D = liuSingularSeriesTruncated 2 D := by
  have e : Barrier.head D = (range (D+1)).filter fun p => p.Prime ∧ 2 < p := by
    ext q
    rw [Barrier.head_iff (Nat.cast_nonneg D),Nat.cast_le,mem_filter,mem_range]
    exact ⟨fun i => ⟨by omega,i.2.2,i.1⟩,fun i => ⟨i.2.2,by omega,i.2.1⟩⟩
  rw [partialC,factor,e,liuSingularSeriesTruncated]
  refine prod_congr rfl fun q m => ?_
  have a := (mem_filter.mp m).2.2
  have d : ¬ q ∣ 2 := fun b => (not_le.mpr a) (Nat.le_of_dvd (by decide) b)
  rw [factor_eq a,liuLocalFactor,if_neg d]
  have j : (2:ℝ) < q := by exact_mod_cast a
  have i : 0 < (q:ℝ)-1 := by linarith
  field_simp
  ring

theorem product_limit : Tendsto partialC atTop (𝓝 c₂) := by
  have t := normalization 1
  rw [show aux 1 = 2 by decide] at t
  have b := tendsto_liuSingularSeriesTruncated 2 (by decide)
  rw [t] at b
  exact b.congr' (Eventually.of_forall fun D => (euler D).symm)

theorem product_step {D : ℕ} (l : 2 ≤ D) :
    partialC (D+1) ≤ partialC D ∧
    (1-1/(D:ℝ)) * partialC D ≤ (1-1/((D:ℝ)+1)) * partialC (D+1) := by
  have p : 0 < partialC D := factor_pos (Thin.good (Nat.cast_nonneg D))
  have h : (2:ℝ) ≤ D := by exact_mod_cast l
  have y : 0 < (D:ℝ) := by linarith
  by_cases r : Nat.Prime (D+1)
  · have a : Barrier.head (D+1:ℕ) = insert (D+1) (Barrier.head D) := by
      ext q
      rw [Barrier.head_iff (Nat.cast_nonneg _),mem_insert,Barrier.head_iff (Nat.cast_nonneg _),
        Nat.cast_le,Nat.cast_le]
      constructor
      · rintro ⟨u,v,b⟩
        exact or_iff_not_imp_left.mpr fun j => ⟨u,by omega,b⟩
      · rintro (rfl|⟨u,v,b⟩)
        · exact ⟨by omega,le_rfl,r⟩
        · exact ⟨u,by omega,b⟩
    have b : D+1 ∉ Barrier.head D := by simp [Barrier.head]
    have w : partialC (D+1) = (1-1/(D:ℝ)^2) * partialC D := by
      rw [partialC,a,factor,prod_insert b,factor_eq (by omega),Nat.cast_add,Nat.cast_one,
        add_sub_cancel_right];rfl
    rw [w]
    refine ⟨mul_le_of_le_one_left p.le (by simp),?_⟩
    apply le_of_eq
    field_simp
    ring
  have a : Barrier.head (D+1:ℕ) = Barrier.head D := by
    ext q
    rw [Barrier.head_iff (Nat.cast_nonneg _),Barrier.head_iff (Nat.cast_nonneg _),
      Nat.cast_le,Nat.cast_le]
    have v (s : q.Prime) : q ≠ D+1 := by rintro rfl;contradiction
    exact ⟨fun k => ⟨k.1,by have := v k.2.2;omega,k.2.2⟩,fun k => ⟨k.1,by omega,k.2.2⟩⟩
  rw [show partialC (D+1) = partialC D by rw [partialC,a];rfl]
  exact ⟨le_rfl,mul_le_mul_of_nonneg_right (sub_le_sub_left
    (one_div_le_one_div_of_le y (by linarith)) _) p.le⟩

#print axioms euler
#print axioms product_step
#print axioms product_limit
end
end GapTwo.Mirror
