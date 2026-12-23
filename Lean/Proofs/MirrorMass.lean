module
public import MirrorScore

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def free (D : ℕ) (P : Finset ℕ) := (odds D).filter fun k => ∀ q ∈ P, ¬ q ∣ k
def mass (D : ℕ) (P : Finset ℕ) := ∑ k ∈ free D P, wt k

theorem one_step {q : ℕ} (p : q.Prime) (P : Finset ℕ) (D : ℕ) :
    (1-Barrier.g q) * mass D P ≤ mass D (insert q P) := by
  have inc : ((free D P).filter fun k => q ∣ k) ⊆ (free D P).image (q * ·) := by
    intro n m
    obtain ⟨h,k,v⟩ := mem_filter.mp m
    obtain ⟨i,b⟩ := mem_filter.mp h
    obtain ⟨u,l,o⟩ := odds_iff.mp i
    have a : k ∣ n := ⟨q,v.trans (mul_comm _ _)⟩
    have c := o.of_dvd_nat a
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨odds_iff.mpr ⟨c.pos,
      (Nat.le_of_dvd u a).trans l,c⟩,fun r s t => b r s (dvd_trans t a)⟩,v.symm⟩
  have bound := sum_le_sum_of_subset_of_nonneg inc (f:=wt) (fun k _ _ => pos k)
  rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left p.pos e),
    sum_congr (s₂ := free D P) rfl (g := fun k => Barrier.g q * wt k) (fun k m => by
      rw [mul p.pos (odds_iff.mp (mem_filter.mp m).1).1,prime p]),←Finset.mul_sum] at bound
  have j : ((free D P).filter fun k => ¬q ∣ k) = free D (insert q P) := by
    ext k
    simp only [free,mem_filter,mem_insert]
    constructor
    · rintro ⟨⟨i,b⟩,c⟩
      refine ⟨i,fun t j => ?_⟩
      rcases j with rfl | j
      · exact c
      · exact b t j
    · exact fun i => ⟨⟨i.1,fun t j => i.2 t (Or.inr j)⟩,i.2 q (Or.inl rfl)⟩
  have g := sum_filter_add_sum_filter_not (free D P) (q ∣ ·) wt
  rw [j] at g
  unfold mass
  linarith only [bound,g]

theorem product (D : ℕ) (P : Finset ℕ) (h : Tail.Good P) :
    Barrier.V P * total D ≤ mass D P := by
  induction P using Finset.induction_on with
  | empty => simp [mass,free,Barrier.V,total]
  | @insert q P j ih =>
    have l := h q (mem_insert_self _ _)
    rw [Barrier.V,prod_insert j,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (ih (h.sub (subset_insert _ _)))
      (sub_nonneg.mpr (Barrier.g_pos l.1).2.1)) (one_step l.2 P D)

#print axioms one_step

end
end GapTwo.Mirror
