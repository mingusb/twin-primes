module
public import LastSlice

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

/-- Pair a row attaining the maximum M with the omitted residue of the
second cover. Only the off-center coefficients need a lower estimate. -/
theorem vacancy {A B D : Finset ℕ} {N M : ℕ} {t : Z}
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r)
    (top : mass A t = M) (ub : ∀ i, mass A i ≤ M) :
    7*(M*N) + act B (ways A D) t ≤ M * (B.card * D.card) + A.card * N := by
  have point (i : Z) (_ : i ∈ univ) :
      M*N + mass A i * ways B D (t-i) ≤ M * ways B D (t-i) + mass A i*N := by
    rcases eq_or_ne i t with rfl|g
    · rw [top,add_comm]
    exact (show _ from by
      have m := Nat.mul_le_mul (show mass A i ≤ M from ub i)
        (show ways B D (t-i) - N ≤ ways B D (t-i) - N from le_rfl)
      have h := v (t-i) (sub_ne_zero.mpr (Ne.symm g))
      have q := Nat.mul_le_mul_left (mass A i) h
      have w := Nat.mul_le_mul_left M h
      rw [Nat.mul_sub,Nat.mul_sub] at m
      omega)
  have sum := sum_le_sum point
  rw [commute,partition,mul_left_comm 7 M N]
  simpa only [sum_add_distrib,← mul_sum,← sum_mul,reverse,counts,total,sum_const,
    card_univ,ZMod.card, smul_eq_mul] using sum


/-- After obtaining the directed cover it is harmless to add unused
summands to the shorter count. Only the inequalities on six classes matter. -/
theorem pad {B D : Finset ℕ} {N : ℕ} (b : B.card ≤ 78)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r) :
    ∃ U : Finset ℕ, U.card = 78 ∧ ∀ r, r ≠ 0 → N ≤ ways U D r := by
  obtain ⟨U,s,k⟩ := Infinite.exists_superset_card_eq B 78 b
  exact ⟨U,k,fun i hi => (v _ hi).trans (sum_le_sum_of_subset s)⟩

theorem row_limit {A B D : Finset ℕ} {N : ℕ}
    (h : A.card=90) (b : B.card = 78)
    (u : ∀ i, N ≤ ways A D i) (v : ∀ r, r ≠ 0 → N ≤ ways B D r)
    (small : 1092 * D.card < 86 * N) (i : Z) : mass A i ≤ 13 := by
  obtain ⟨t,_,ht⟩ := exists_max_image univ (mass A) univ_nonempty
  have ub (r : Z) := ht r (mem_univ r)
  have g := vacancy (A:=A) (t:=t) v rfl ub
  have w := sum_le_sum (s:=B) (fun a _ => u (t-a))
  rw [sum_const,smul_eq_mul] at w
  change B.card*N ≤ act B (ways A D) t at w
  specialize ht i (mem_univ i)
  by_contra! p
  have z := Nat.mul_le_mul_right (7*N-78*D.card) (show 14 ≤ mass A t by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at z
  rw [h,b,mul_left_comm (mass A t) 78 D.card] at g
  rw [mul_left_comm (mass A t) 7 N, mul_left_comm (mass A t) 78 D.card] at z
  rw [b] at w
  omega

#print axioms row_limit
end Last
end
end PrimeWindows.Gap.Extract.Modular
