import SevenLedger

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

/-! Every directed cover of a set containing zero uses zero.
Use a different omitted class for each of six translates of the convolution. -/
theorem anchored {A B D : Finset ℕ} {N : ℕ} (h : A.card=90) (b : B.card ≤ 78)
    (u : ∀ r, N ≤ ways A D r)
    (r t : Z) (v : ∀ s, s ≠ r-t → N ≤ ways B D s)
    (zero : 0 ∈ B) (c : Z → ℕ) (k : ∀ i, mass A i=12+c i) (z : ∑ i, c i = 6)
    (ht : c t = 0) : 468*N ≤ 5994*D.card + ways A D r := by
  have lo : 6*N ≤ ∑ i, c i * ways B D (r-i) := by
    conv_lhs => rw [← z,sum_mul]
    apply sum_le_sum
    intro i _
    by_cases e : i=t
    · rw [e,ht,zero_mul,zero_mul]
    exact Nat.mul_le_mul_left _ (v (r-i) (fun a => e (by exact sub_right_inj.mp a)))
  have high := shifted (B:=B.erase 0) u r
  have eq : act (B.erase 0) (ways A D) r + ways A D r = act A (ways B D) r := by
    rw [← commute A B D r]
    unfold act
    simpa only [Nat.cast_zero,sub_zero] using sum_erase_add B
      (fun i => ways A D (r-i)) zero
  rw [partition A (ways B D)] at eq
  simp only [k,add_mul,sum_add_distrib,← mul_sum,reverse,counts] at eq
  rw [h] at high
  have j := card_erase_add_one zero
  have upper : (B.erase 0).card ≤ 77 := by omega
  have lower : 6*N ≤ 78*D.card := by
    have hab := (Nat.add_le_add_left (u 0) (6*N)).trans (height u 0)
    rw [h] at hab
    omega
  have dif := Nat.mul_le_mul_right (78*D.card-6*N) upper
  rw [Nat.mul_sub] at dif
  have aux : (B.erase 0).card*(6*N) ≤ (B.erase 0).card*(78*D.card) :=
    Nat.mul_le_mul_left _ lower
  rw [← j,add_mul,one_mul] at eq
  rw [show (B.erase 0).card * (90 * D.card) =
        (B.erase 0).card*(78*D.card)+12*((B.erase 0).card*D.card) by ring] at high
  omega

theorem compare {A D : Finset ℕ} {N : ℕ} (h : A.card ≤ 90)
    (l : ∀ r, A.card ≤ 78+mass A r) (u : ∀ r, N ≤ ways A D r)
    (sub : ∀ j : Z, j ≠ 0 → ∃ B : Finset ℕ, B.card ≤ 78 ∧ 0 ∈ B ∧
      ∀ i : Z, i ≠ j → N ≤ ways B D i) :
    2809*N ≤ 36054*D.card := by
  rcases h.eq_or_lt with e|e
  · obtain ⟨c,k,z,t,ht⟩ := reduced e (fun r => by specialize l r;omega)
    have m (r : Z) (mr : r ∈ univ.erase t) : 468*N ≤ 5994*D.card + ways A D r := by
      obtain ⟨B,b,o,v⟩ := sub (r-t) (sub_ne_zero.mpr (mem_erase.mp mr).1)
      exact anchored e b u r t v o c k z ht
    have g := sum_le_sum m
    have j : (univ.erase t).card = 6 := by rw [card_erase_of_mem (mem_univ t),card_univ,ZMod.card]
    rw [sum_add_distrib,sum_const,sum_const,j,smul_eq_mul,smul_eq_mul] at g
    have y := sum_erase_add univ (ways A D) (mem_univ t)
    rw [counts,e] at y
    specialize u t
    omega
  · have m := ((Nat.add_le_add_left (u 0) (6*N)).trans (height u 0)).trans
      (Nat.mul_le_mul_right _ (show A.card ≤ 89 by omega))
    omega
#print axioms compare

end
end PrimeWindows.Gap.Extract.Modular
