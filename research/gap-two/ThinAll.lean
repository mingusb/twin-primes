import ThinUniform

/-! The same A works for every k, including k chosen after X. -/
namespace GapTwo.Thin
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section

def cap (A : ℝ) (X k : ℕ) := A * ((k:ℝ)+8) * forecast X * Drift.scale X ^ (k-1)

theorem simultaneous : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
    ((Tail.few X k).card:ℝ) ≤ cap A X k := by
  obtain ⟨A,p,g⟩ := uniform_mass
  refine ⟨A,p,?_⟩
  filter_upwards [g,Drift.scale_limit.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1] with X w v x
  intro k
  obtain ⟨a,_,ek⟩ := e_prop k
  have r : 0 < Drift.scale X := by linarith
  have d : 0 ≤ discount X := inv_nonneg.mpr r.le
  have b : discount X ≤ 1 := (inv_lt_one_of_one_lt₀ v).le
  have t : ((Tail.few X k).card:ℝ) * discount X ^ (k-1) ≤
      A * ((k:ℝ)+8) * forecast X := by
    rw [←nsmul_eq_mul,←sum_const]
    refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => pow_nonneg d _)).trans (w k))
    intro p m
    obtain ⟨i,q⟩ := mem_filter.mp m
    have f := (mem_Ioc.mp (mem_filter.mp i).1).1
    have z := omitted x ek a (by omega : X < p+2) q
    exact pow_le_pow_of_le_one d b (show (Tail.hit (panel (e k) X) (p+2)).card ≤ k-1 by omega)
  rwa [discount,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at t

def exactCount (X k : ℕ) :=
  (primes X).filter fun p => cardFactors (p+2) = k

theorem each : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
    ((exactCount X k).card:ℝ) ≤ cap A X k := by
  obtain ⟨A,a,t⟩ := simultaneous
  refine ⟨A,a,?_⟩
  filter_upwards [t] with X b
  intro k
  have i : exactCount X k ⊆ Tail.few X k := fun _ m => mem_filter.mpr
    ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.le⟩
  exact (Nat.cast_le.mpr (card_le_card i)).trans (b k)

#print axioms simultaneous
#print axioms each
end
end GapTwo.Thin
