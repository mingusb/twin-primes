module
public import LastMax

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

/-- An omitted mark in the 7 by 13 table costs one entire translate of
D. This bounds even its most populated class. -/
theorem max_gap {A D : Finset ℕ} {N : ℕ} (h : A.card=90)
    (u : ∀ i, N ≤ ways A D i)
    (ub : ∀ i, mass A i ≤ 13) (x : Z) : N + mass D x ≤ 13*D.card := by
  obtain ⟨t,w⟩ : ∃ i, mass A i ≤ 12 := by
    by_contra! bad
    have p := sum_le_sum (s:=(univ:Finset Z))
      (fun i _ => show 13 ≤ mass A i from bad i)
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul,total] at p
    omega
  let r := x+t
  have q := sum_le_sum (s:=univ.erase t) (fun i _ =>
    Nat.mul_le_mul_right (mass D (r-i)) (ub i))
  have e := Nat.mul_le_mul_right (mass D (r-t)) w
  have g : ways A D r + mass D (r-t) ≤ 13*D.card := by
    unfold ways
    rw [partition,← total D,← reverse (mass D) r,mul_sum]
    rw [← sum_erase_add _ _ (mem_univ t),← sum_erase_add _ (fun i => 13*mass D (r-i)) (mem_univ t)]
    omega
  have k := u r
  rw [show r-t=x from add_sub_cancel_right ..] at g
  omega

theorem min_gap {B D : Finset ℕ} {N : ℕ} (b : B.card = 78)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r) :
    ∃ t, N + 13 * mass D t ≤ 13*D.card := by
  obtain ⟨t, _, h⟩ := exists_min_image univ (mass D) univ_nonempty
  refine ⟨t,?_⟩
  have p := sum_le_sum (s:=B) (fun i _ => h (0-(i:Z)) (mem_univ _))
  rw [sum_const,smul_eq_mul] at p
  change B.card*mass D t ≤ ways B D 0 at p
  have m := sum_le_sum (s:=univ.erase (0:Z)) (f:=fun _ => N)
    (g:=ways B D) (fun i hi => v i (mem_erase.mp hi).1)
  have k : (univ.erase (0:Z)).card = 6 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [sum_const,k,smul_eq_mul] at m
  have g := counts B D
  rw [← sum_erase_add _ _ (mem_univ (0:Z)),b] at g
  rw [b] at p
  omega

theorem overlap {A : Finset ℕ} (n : A.card=89) (ub : ∀ i, mass A i ≤ 13)
    (t : Z) : ∃ i, mass A (i+t) = 13 ∧ mass A i = 13 := by
  by_contra! bad
  have g (i : Z) (_ : i ∈ univ) : mass A (i+t) + mass A i ≤ 25 := by
    have a := ub (i+t)
    have c := ub i
    specialize bad i
    omega
  have q := sum_le_sum g
  have sh : ∑ r, mass A (r+t) = A.card :=
    (Fintype.sum_equiv (Equiv.addRight t) _ (mass A) (fun _ => rfl)).trans (total A)
  rw [sum_add_distrib,sh,total,sum_const,card_univ,ZMod.card,smul_eq_mul] at q
  omega

#print axioms max_gap
#print axioms min_gap
#print axioms overlap

end Last

end
end PrimeWindows.Gap.Extract.Modular
