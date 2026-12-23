import MirrorAdjust

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

variable {P : Finset ℕ} {D q : ℕ}

theorem part_increases (P : Finset ℕ) : Monotone (part P) := by
  intro d D h
  exact sum_le_sum_of_subset_of_nonneg (fun _ m => by
    obtain ⟨u,b,o⟩ := odds_iff.mp m
    exact odds_iff.mpr ⟨u,b.trans h,o⟩) (fun _ _ _ => weight_pos _ _)

theorem grows (P : Finset ℕ) (q : ℕ) : Monotone (changeAt P q) := by
  intro d D h
  rw [changeAt,changeAt,part,part,part,part,←sum_sub_distrib,←sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg (fun _ m => by
    obtain ⟨u,b,o⟩ := odds_iff.mp m
    exact odds_iff.mpr ⟨u,b.trans h,o⟩)
    (fun _ _ _ => sub_nonneg.mpr (monotone (subset_insert _ _) _))

theorem scaled (P : Finset ℕ) (D : ℕ) (p : q.Prime) (o : Odd q) :
    ∑ k ∈ odds D with q ∣ k, weight P k = rate P q * part P (D/q) := by
  have e : ((odds D).filter fun k => q ∣ k) = (odds (D/q)).image (q*·) := by
    ext n
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨h,k,rfl⟩
      obtain ⟨_,a,t⟩ := odds_iff.mp h
      have i := t.of_dvd_nat (dvd_mul_left k q)
      exact ⟨k,odds_iff.mpr ⟨i.pos,(Nat.le_div_iff_mul_le p.pos).mpr
        ((mul_comm k q).trans_le a),i⟩,rfl⟩
    · rintro ⟨k,h,rfl⟩
      obtain ⟨u,a,t⟩ := odds_iff.mp h
      exact ⟨odds_iff.mpr ⟨Nat.mul_pos p.pos u,(mul_comm _ _).trans_le
        ((Nat.le_div_iff_mul_le p.pos).mp a),o.mul t⟩,dvd_mul_right _ _⟩
  rw [e,sum_image (fun _ _ _ _ a => Nat.eq_of_mul_eq_mul_left p.pos a),part,Finset.mul_sum]
  exact sum_congr rfl fun k m => by_prime P p (odds_iff.mp m).1

theorem step (D : ℕ) (p : q.Prime) (a : 3 ≤ q) (j : q ∉ P) :
    changeAt P q D = Barrier.g q * changeAt P q (D/q) +
      (Barrier.g q - (q:ℝ)⁻¹) * part P (D/q) := by
  have o := p.odd_of_ne_two (by omega)
  have w (k : ℕ) (b : ¬ q ∣ k) : weight (insert q P) k = weight P k := by
    apply Finsupp.prod_congr
    intro r m
    rw [Nat.support_factorization] at m
    have t : r ≠ q := fun h => b (h ▸ (Nat.mem_primeFactors.mp m).2.1)
    simp [rate,t]
  rw [changeAt,part,part,←sum_filter_add_sum_filter_not (odds D) (q ∣ ·)
    (weight (insert q P)), ←sum_filter_add_sum_filter_not (odds D) (q ∣ ·) (weight P),
    scaled _ _ p o,scaled _ _ p o,
    sum_congr (g := weight P) (s₂ := (odds D).filter (fun k => ¬q ∣ k)) rfl
      (fun k i => w k (mem_filter.mp i).2),
    rate,rate,if_pos (mem_insert_self q P),if_neg j,changeAt]
  ring

theorem upper_step (D : ℕ) (p : q.Prime) (a : 3 ≤ q) (j : q ∉ P) :
    (1-Barrier.g q) * part (insert q P) D ≤ (1-(q:ℝ)⁻¹) * part P D := by
  have b := Barrier.g_pos a
  have k : 0 ≤ Barrier.g q - (q:ℝ)⁻¹ := sub_nonneg.mpr (by simpa using b.2.2)
  have u := (step D p a j).trans_le (add_le_add
    (mul_le_mul_of_nonneg_left (grows P q (Nat.div_le_self D q)) b.1)
    (mul_le_mul_of_nonneg_left (part_increases P (Nat.div_le_self D q)) k))
  unfold changeAt at u
  linarith only [u]

#print axioms step
#print axioms upper_step
end
end GapTwo.Mirror
