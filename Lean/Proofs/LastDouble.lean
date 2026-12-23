module
public import LastFocus

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

variable {B C D : Finset ℕ} {N : ℕ} {j : Z}
theorem onepart (B D : Finset ℕ) (j r : Z) :
    mass B j * mass D (r-j) ≤ ways B D r := by
  unfold ways
  rw [partition]
  exact single_le_sum (f:=fun s => mass B s * mass D (r-s))
    (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem either (b : B.card = 78) (a : ∀ i, 600*mass D i ≤ 11*N)
    (v : ∀ i, i ≠ 0 → N ≤ ways B D i) (t : 600*D.card ≤ 47*N)
    (peak : 69 ≤ mass B j) (i : Z) :
    2400*(mass D (-j)+mass D i) ≤ 35*N := by
  have e := (budget b v).1
  by_cases u : i = -j
  · have p := onepart B D j 0
    rw [zero_sub] at p
    have z := Nat.mul_le_mul_right (mass D (-j)) peak
    rw [u]
    omega
  have r := (budget b v).2 (i+j) (by intro z; exact u (eq_neg_of_add_eq_zero_left z))
  have p := onepart B D j (i+j)
  rw [add_sub_cancel_right] at p
  have q (s : Z) (y : s ≠ -j) : 1*(600*mass D s) ≥ 7*N := by
    have g := outside b a v peak s y
    omega
  have k := middle b q
  have m : (78-mass B j)*(7*N) + mass B j * (600*(mass D (-j)+mass D i)) ≤ 666*N := by
    rw [Nat.one_mul,Nat.one_mul] at k
    rw [Nat.mul_add 600,Nat.mul_add (mass B j),←Nat.add_assoc,
        ← Nat.mul_left_comm 600 (mass B j) (mass D i)]
    omega
  by_contra! big
  have hh := Nat.mul_lt_mul_of_pos_left big (show 0 < mass B j by omega)
  have g := Nat.mul_le_mul_right N peak
  have u := Nat.mul_le_mul_right N (show 78 ≤ 78-mass B j+mass B j by omega)
  linarith only [hh,g,m,u,Nat.zero_le N]

theorem combined_slices (b : B.card=78) (z : 0 ∈ D)
    (p : ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D)
    (a : ∀ i, 2400*(mass D (-j)+mass D i) ≤ 35*N) (r : Z) :
    2400*(ways B C (r+j) + ways B C r) ≤ 78*(35*N + 2400) := by
  have k (i : ℕ) (_ : i ∈ B) :
      2400*(mass C (r+j-i) + mass C (r-i)) ≤ 35*N + 2400 := by
    have u := a 0
    by_cases g : 0 < mass C (r+j-i)
    · by_cases h : 0 < mass C (r-i)
      · have w := adjacent z p g h
        rw [show r+j-i-(r-i:Z)=j by abel,show r-i-(r+j-i:Z) = -j by abel] at w
        specialize a j
        omega
      have w := alone z p (r+j-i)
      omega
    have w := alone z p (r-i)
    omega
  have m := sum_le_sum k
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,b] at m
  exact m

#print axioms combined_slices

end Last

end
end PrimeWindows.Gap.Extract.Modular
