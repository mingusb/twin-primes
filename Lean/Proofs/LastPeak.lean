module
public import LastDeficit

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

variable {B D : Finset ℕ} {N : ℕ}
def lack (D : Finset ℕ) (N : ℕ) (j : Z) := 11*N-600*mass D j

theorem budget {B : Finset ℕ} (b : B.card = 78)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r) :
    6*N + ways B D 0 ≤ 78*D.card ∧
    ∀ r, r ≠ 0 → 5*N + ways B D 0 + ways B D r ≤ 78*D.card := by
  let S := univ.erase (0:Z)
  have k : S.card = 6 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have g := counts B D
  rw [← sum_erase_add _ _ (mem_univ (0:Z)),b] at g
  change (∑ i ∈ S, ways B D i) + _ = _ at g
  constructor
  · have m := sum_le_sum (s:=S) (f:=fun _ => N)
      (g:=ways B D) (fun i hi => v i (mem_erase.mp hi).1)
    rw [sum_const,k,smul_eq_mul] at m
    omega
  intro r hr
  have s : r ∈ S := mem_erase.mpr ⟨hr,mem_univ _⟩
  have m := sum_le_sum (s:=S.erase r) (f:=fun _ => N)
    (g:=ways B D) (fun i hi => v i (mem_erase.mp (mem_of_mem_erase hi)).1)
  rw [sum_const,card_erase_of_mem s,k,smul_eq_mul] at m
  rw [← sum_erase_add _ _ s] at g
  omega

theorem identity (b : B.card = 78) (a : ∀ i, 600*mass D i ≤ 11*N) (r : Z) :
    act B (lack D N) r + 600*ways B D r = 858*N := by
  unfold ways act
  rw [mul_sum,←sum_add_distrib]
  calc
    _ = ∑ _i ∈ B, 11*N := sum_congr rfl (fun i _ => Nat.sub_add_cancel (a _))
    _ = _ := by rw [sum_const,smul_eq_mul,b];omega

theorem top (b : B.card = 78) (a : ∀ i, 600*mass D i ≤ 11*N)
    (v : ∀ i, i ≠ 0 → N ≤ ways B D i) (t : 600*D.card ≤ 47*N)
    (n : 0 < N) {j : Z} (m : ∀ i, mass B i ≤ mass B j) :
    27 ≤ mass B j := by
  by_contra! p
  have h := sum_le_sum (s:=univ) (fun i _ =>
    Nat.mul_le_mul_right (lack D N (0-i)) (show mass B i ≤ 26 from (m i).trans (by omega)))
  rw [← partition,← mul_sum,reverse] at h
  have k : (∑ i, lack D N i) + 600*D.card = 77*N := by
    rw [← total D,mul_sum,←sum_add_distrib]
    calc
      _ = ∑ _i : Z, 11*N := sum_congr rfl (fun i _ => Nat.sub_add_cancel (a _))
      _ = _ := by rw [sum_const,card_univ,ZMod.card,smul_eq_mul];omega
  have u := (budget b v).1
  have l := identity b a 0
  omega

#print axioms top

end Last

end
end PrimeWindows.Gap.Extract.Modular
