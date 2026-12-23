module
public import CyclicCover

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
namespace Triad
open Cyclic
abbrev Z3 := ZMod 3

/-- A 145-point set loses at least 48 marks on deleting any class.
Consequently two classes have size 48 and the other has size 49. -/
theorem split {A : Finset ℕ} (h : A.card = 145)
    (l : ∀ r : Z3, 48 ≤ Cyclic.mass A r) :
    ∃ u : Z3, ∀ r, Cyclic.mass A r = 48+if r=u then 1 else 0 := by
  let c (r : Z3) := Cyclic.mass A r-48
  have e (r : Z3) : Cyclic.mass A r = 48+c r := (Nat.add_sub_of_le (l r)).symm
  have n := total (p:=3) A
  simp only [h,e,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at n
  have s : ∑ r, c r = 1 := by
    change 144+(∑ r, c r) = 145 at n
    exact Nat.add_left_cancel n
  obtain ⟨u,hu,w⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ r, c r ≠ 0 by omega)
  have m := sum_erase_add univ c hu
  rw [s] at m
  have y : ∑ r ∈ univ.erase u, c r = 0 := by omega
  refine ⟨u,fun r => ?_⟩
  rw [e]
  split
  · subst r;omega
  · have v := sum_eq_zero_iff_of_nonneg (s:=univ.erase u)
      (fun i _ => Nat.zero_le (c i)) |>.mp y r (mem_erase.mpr ⟨by assumption,mem_univ _⟩)
    rw [v]

theorem minmass {A D : Finset ℕ} {N : ℕ} (h : A.card=145)
    (l : ∀ r : Z3, 48 ≤ Cyclic.mass A r) (u : ∀ r : Z3, N ≤ ways A D r) (i : Z3) :
    N ≤ 48*D.card+Cyclic.mass D i := by
  obtain ⟨v,w⟩ := split h l
  specialize u (i+v)
  rw [ways,partition] at u
  simp only [w,add_mul,sum_add_distrib,←mul_sum,reverse,total,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,add_sub_cancel_right] at u
  exact u

theorem two_classes {B D : Finset ℕ} {N : ℕ} (v : ∀ r : Z3, r ≠ 0 → N ≤ ways B D r) :
    2*N + ways B D (0:Z3) ≤ B.card * D.card := by
  have q := sum_le_sum (s:=univ.erase (0:Z3)) (f:=fun _ => N)
    (g:=ways B D) (fun i m => v _ (mem_erase.mp m).1)
  have k : (univ.erase (0:Z3)).card = 2 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [sum_const,k,smul_eq_mul] at q
  rw [← counts (p:=3),← sum_erase_add _ _ (mem_univ (0:Z3))]
  exact Nat.add_le_add_right q _

theorem both {A B D : Finset ℕ} {N : ℕ} (h : A.card≤145) (b : B.card ≤97)
    (l : ∀ r : Z3, A.card ≤ 97+Cyclic.mass A r) (u : ∀ r : Z3, N ≤ ways A D r)
    (v : ∀ r : Z3, r ≠ 0 → N ≤ ways B D r) : 99*N ≤ 4753*D.card := by
  rcases h.eq_or_lt with e|e
  · have low := minmass e (fun r => by specialize l r;omega) u
    have k := two_classes v
    have z := sum_le_sum (s:=B) (fun i _ => low (0-(i:Z3)))
    have s : B.card*N ≤ B.card*(48*D.card)+ways B D (0:Z3) := by
      simpa only [ways,act,sum_add_distrib,sum_const,smul_eq_mul] using z
    have t : 2*N ≤ B.card*(49*D.card-N) := by
      have f : B.card*(49*D.card) = B.card*(48*D.card)+B.card*D.card := by ring
      rw [Nat.mul_sub];omega
    have limit := t.trans (Nat.mul_le_mul_right _ b)
    omega
  · have j := sum_le_sum (s:=univ) (fun i _ => u i)
    rw [sum_const,smul_eq_mul,card_univ,ZMod.card,counts] at j
    have w := j.trans (Nat.mul_le_mul_right _ (show A.card ≤ 144 by omega))
    omega

#print axioms both

end Triad
end
end PrimeWindows.Gap.Extract.Modular
