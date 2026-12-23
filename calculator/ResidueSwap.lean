import ResidueBins

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

/-- An ordinary cover of seven equal rows. Count pairs, not distinct sums.
Every row gets at least N representations, hence any row gets at most
the total minus 6N. -/
theorem height {A D : Finset ℕ} {N : ℕ} (u : ∀ r, N ≤ ways A D r) (r : Z) :
    6*N + ways A D r ≤ A.card * D.card := by
  have q := sum_le_sum (s:=univ.erase r) (f:=fun _ => N)
    (g:=ways A D) (fun i _ => u i)
  have k : (univ.erase r).card = 6 := by
    rw [card_erase_of_mem (mem_univ r),card_univ,ZMod.card]
  rw [sum_const,k,smul_eq_mul] at q
  rw [← counts,← sum_erase_add _ _ (mem_univ r)]
  exact Nat.add_le_add_right q _

theorem shifted {A B D : Finset ℕ} {N : ℕ} (u : ∀ r, N ≤ ways A D r) (r : Z) :
    B.card*(6*N) + act B (ways A D) r ≤ B.card*(A.card*D.card) := by
  have m := sum_le_sum (s:=B) (fun b _ => height u (r-b))
  simpa only [act,sum_add_distrib,sum_const,smul_eq_mul] using m

theorem reduced {A : Finset ℕ} (h : A.card = 90) (l : ∀ r, 12 ≤ mass A r) :
    ∃ c : Z → ℕ, (∀ r, mass A r = 12+c r) ∧ (∑ r, c r) = 6 ∧ ∃ t, c t = 0 := by
  let c := fun r => mass A r-12
  have e (r : Z) : mass A r = 12+c r := (Nat.add_sub_of_le (l r)).symm
  have n := total A
  simp only [h,e,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at n
  refine ⟨c,e,by omega,?_⟩
  by_contra! p
  have w := sum_le_sum (s:=(univ:Finset Z)) (f:=fun _ => 1) (g:=c) (fun r _ =>
    Nat.one_le_iff_ne_zero.mpr (p r))
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at w
  omega

theorem doubled {A B D : Finset ℕ} {N : ℕ} (h : A.card=90) (b : B.card ≤ 78)
    (l : ∀ r, 12 ≤ mass A r) (u : ∀ r, N ≤ ways A D r)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r) : 474*N ≤ 6084*D.card := by
  obtain ⟨c,k,z,t,ht⟩ := reduced h l
  have m : 6*N ≤ ∑ r, c r * ways B D (t-r) := by
    conv_lhs => rw [← z, sum_mul]
    apply sum_le_sum
    intro r _
    by_cases e : r=t
    · rw [e,ht,zero_mul,zero_mul]
    exact Nat.mul_le_mul_left _ (v _ (sub_ne_zero.mpr (Ne.symm e)))
  have a := shifted (B:=B) u t
  rw [h,commute,partition] at a
  simp only [k,add_mul,sum_add_distrib,← mul_sum,reverse,counts] at a
  have y : 6*N ≤ B.card*(78*D.card-6*N) := by
    rw [Nat.mul_sub]
    have w : B.card*(6*N)+6*N ≤ B.card*(78*D.card) := by
      linear_combination (norm := ring_nf) a + m
      exact le_rfl
    omega
  have r := y.trans (Nat.mul_le_mul_right _ b)
  omega

theorem joint {A B D : Finset ℕ} {N : ℕ} (h : A.card ≤ 90) (b : B.card ≤ 78)
    (l : ∀ r, A.card ≤ 78 + mass A r) (u : ∀ r, N ≤ ways A D r)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r) : 474*N ≤ 6084*D.card := by
  rcases h.eq_or_lt with e|e
  · exact doubled e b (by intro r;specialize l r;omega) u v
  have w := (Nat.add_le_add_left (u 0) (6*N)).trans (height u 0)
  have m := w.trans (Nat.mul_le_mul_right _ (show A.card ≤ 89 by omega))
  omega
#print axioms joint

end
end PrimeWindows.Gap.Extract.Modular
