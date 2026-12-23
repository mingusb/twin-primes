import ChenSplit

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
noncomputable section

def duo (k X : ℕ) := (primes X).filter
  (fun p => k+1 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ k+2)

def special (k X : ℕ) := (primes X).filter
  (fun p => ∃ m ∈ blocks k X, ∃ s : ℕ, Nat.Prime s ∧ m*s = p+2)

theorem covered (k : ℕ) : Packet.covered (special k) (blocks k) := by
  refine Eventually.of_forall ?_
  intro X
  refine ⟨filter_subset _ _,?_⟩
  intro p m
  obtain ⟨j,u,w,s,b,t⟩ := mem_filter.mp m
  obtain ⟨h,y⟩ := mem_Ioc.mp (mem_filter.mp j).1
  have a : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*s)
  exact ⟨u,w,s,(slice_iff a).mpr ⟨by omega,by omega,b⟩,t⟩

theorem separate (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    Set.PairwiseDisjoint (↑(Pool.pool k X) : Set ℕ) (fun Q => rows X Q (base X)) := by
  filter_upwards [Pool.short k,eventually_ge_atTop 1] with X t x
  have u {Q R p : ℕ} (i : Q ∈ Pool.pool k X)
      (h : p ∈ rows X Q (base X)) (g : p ∈ rows X R (base X)) : Q ∣ R := by
    obtain ⟨_,d,w⟩ := mem_filter.mp g
    have e := Pool.good i
    have b : Q.primeFactors ⊆ base X :=
      inside (by norm_num : (0.00002:ℝ) ≤ 0.1) x e.2.1 (t Q i).1
    have c : Q.Coprime ((p+2)/R) := by
      apply Nat.coprime_of_dvd
      intro q a v j
      have m := b (Nat.mem_primeFactors.mpr ⟨a,v,e.1.ne'⟩)
      exact a.ne_one ((Nat.Coprime.of_dvd_left (dvd_prod_of_mem (fun u => u) m) w).eq_one_of_dvd j)
    apply c.dvd_of_dvd_mul_right
    rw [Nat.mul_div_cancel' d]
    exact (mem_filter.mp h).2.1
  intro Q i R j d
  exact disjoint_left.mpr (fun _ a e => d (Nat.dvd_antisymm (u i a e) (u j e a)))

def chargeSet (X Q p : ℕ) := (medium X).filter fun q => q ∣ (p+2)/Q

theorem cases {k X Q p : ℕ} (i : Q ∈ Pool.pool k X) (l : 2*Q ≤ X)
    (j : p ∈ rows X Q (base X)) :
    p ∈ duo k X ∨ (1 ≤ (chargeSet X Q p).card ∧
      (p ∈ squares X ∨ p ∈ special k X ∨ 2 ≤ (chargeSet X Q p).card)) := by
  obtain ⟨m,d,w⟩ := mem_filter.mp j
  obtain ⟨z,pr⟩ := mem_filter.mp m
  obtain ⟨a,h⟩ := mem_Ioc.mp z
  obtain ⟨g,_,e⟩ := Pool.good i
  have u := Cof.long g l a
  have t := cardFactors_mul g.ne' (by omega : (p+2)/Q ≠ 0)
  rw [Nat.mul_div_cancel' d,e] at t
  by_cases b : cardFactors ((p+2)/Q) < 3
  · have := cardFactors_pos_iff_one_lt.mpr u
    exact .inl (mem_filter.mpr ⟨m,by omega,by omega⟩)
  have y : (p+2)/Q ≤ Y X := (Nat.div_le_self _ _).trans (by unfold Y;omega)
  have o : Odd ((p+2)/Q) := by
    apply Nat.not_even_iff_odd.mp
    intro r
    have v := r.mul_left Q
    rw [Nat.mul_div_cancel' d] at v
    exact Nat.not_even_iff_odd.mpr ((pr.odd_of_ne_two (by omega)).add_even (by decide)) v
  obtain ⟨q,qm,qt,r⟩ := cases_three u y o w (le_of_not_gt b)
  have j1 : q ∈ chargeSet X Q p := mem_filter.mpr ⟨qm,qt⟩
  refine .inr ⟨card_pos.mpr ⟨q,j1⟩,?_⟩
  rcases r with r|⟨f,mf,s,ps,eq⟩|⟨r,rm,rt,rf⟩
  · exact .inl (mem_filter.mpr ⟨m,q,qm,r.trans (Nat.div_dvd_of_dvd d)⟩)
  · right;left
    refine mem_filter.mpr ⟨m,key (Q,f),mem_image_of_mem _ (mem_product.mpr ⟨i,mf⟩),s,ps,?_⟩
    change Q * Triple.join f * s = p+2
    rw [mul_assoc,eq,Nat.mul_div_cancel' d]
  · have g : ({q,r} : Finset ℕ) ⊆ chargeSet X Q p :=
      insert_subset j1 (singleton_subset_iff.mpr (mem_filter.mpr ⟨rm,rt⟩))
    exact .inr (.inr ((show 2 ≤ ({q,r} : Finset ℕ).card by simp [rf]).trans (card_le_card g)))

#print axioms covered
#print axioms separate
#print axioms cases
end
end GapTwo.Chen
