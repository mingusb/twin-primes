module
public import LastPeak

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

variable {B D : Finset ℕ} {N h z : ℕ} {j : Z}
theorem outside (b : B.card = 78) (a : ∀ i, 600*mass D i ≤ 11*N)
    (v : ∀ i, i ≠ 0 → N ≤ ways B D i) (peak : h ≤ mass B j)
    (i : Z) (d : i ≠ -j) : 11*h*N ≤ h*(600*mass D i) + 258*N := by
  have m : h*lack D N i ≤ act B (lack D N) (i+j) := by
    rw [partition]
    apply le_trans _ (single_le_sum (f:=fun r => mass B r*lack D N (i+j-r))
      (fun _ _ => Nat.zero_le _) (mem_univ j))
    rw [add_sub_cancel_right]
    exact Nat.mul_le_mul_right _ peak
  have c := identity b a (i+j)
  have y := v (i+j) (by intro z;exact d (eq_neg_of_add_eq_zero_left z))
  have t := congrArg (h * ·) (show lack D N i + 600*mass D i = 11*N from Nat.sub_add_cancel (a i))
  rw [Nat.mul_add,←Nat.mul_assoc h 11,Nat.mul_comm h 11] at t
  omega

theorem erase_mass (b : B.card = 78) (j : Z) :
    ∑ i ∈ univ.erase j, mass B i = 78-mass B j := by
  have g := total B
  rw [←sum_erase_add _ _ (mem_univ j),b] at g
  omega

theorem middle (b : B.card = 78) (d : ∀ i : Z, i ≠ -j → h*(600*mass D i) ≥ z*N) :
    (78-mass B j)*(z*N) + mass B j*(h*(600*mass D (-j))) ≤ h*(600*ways B D 0) := by
  have g := sum_le_sum (s:=univ.erase j) (fun i hi => Nat.mul_le_mul_left (mass B i)
    (d (0-i) (by simpa using (mem_erase.mp hi).1)))
  rw [←sum_mul,erase_mass b] at g
  unfold ways
  rw [partition,←sum_erase_add _ _ (mem_univ j),zero_sub,mul_add,mul_add h]
  apply add_le_add
  · rw [mul_sum,mul_sum]
    apply g.trans
    refine sum_le_sum fun i _ => ?_
    exact le_of_eq (by ring)
  exact le_of_eq (by ring)

theorem improve (b : B.card = 78) (a : ∀ i, 600*mass D i ≤ 11*N)
    (v : ∀ i, i ≠ 0 → N ≤ ways B D i) (t : 600*D.card ≤ 47*N)
    (n : 0 < N) (peak : h ≤ mass B j) :
    (78-mass B j)*(11*h-258) ≤ 66*h := by
  have d (i : Z) (w : i ≠ -j) : h*(600*mass D i) ≥ (11*h-258)*N := by
    rw [Nat.sub_mul]
    have g := outside b a v peak i w
    omega
  have l := middle b d
  have u : 600*ways B D 0 ≤ 66*N := by have e := (budget b v).1; omega
  have c := (Nat.le_add_right _ _).trans (l.trans (Nat.mul_le_mul_left h u))
  rw [←Nat.mul_assoc,←Nat.mul_assoc h,Nat.mul_comm h 66] at c
  exact Nat.le_of_mul_le_mul_right c n

theorem focus (b : B.card = 78) (a : ∀ i, 600*mass D i ≤ 11*N)
    (v : ∀ i, i ≠ 0 → N ≤ ways B D i) (t : 600*D.card ≤ 47*N)
    (n : 0 < N) (m : ∀ i, mass B i ≤ mass B j) :
    69 ≤ mass B j := by
  have q := top b a v t n m
  have g := improve b a v t n q
  have p := improve b a v t n (show 33 ≤ mass B j by omega)
  have r := improve b a v t n (show 58 ≤ mass B j by omega)
  have s := improve b a v t n (show 68 ≤ mass B j by omega)
  omega

#print axioms focus

end Last

end
end PrimeWindows.Gap.Extract.Modular
