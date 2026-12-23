module
public import LastAccount

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

variable {A B C D : Finset ℕ} {j : Z} {N U T h k : ℕ}

/-- Widen the cap on each class to U, then keep all seven deficits. -/
def lossAt (D : Finset ℕ) (U : ℕ) (i : Z) := U - mass D i

theorem balance (b : B.card = 78) (a : ∀ i, mass D i ≤ U) (i : Z) :
    act B (lossAt D U) i + ways B D i = 78*U := by
  unfold ways act
  rw [←sum_add_distrib]
  exact (sum_congr rfl (g:=fun _ => U) fun _ _ =>
    Nat.sub_add_cancel (a _)).trans (by rw [sum_const,smul_eq_mul,b])

theorem spent (a : ∀ i, mass D i ≤ U) :
    (∑ i, lossAt D U i) + D.card = 7*U := by
  rw [← total D,←sum_add_distrib]
  exact (sum_congr rfl (g:=fun _ => U) fun _ _ =>
    Nat.sub_add_cancel (a _)).trans (by rw [sum_const,card_univ,ZMod.card,smul_eq_mul])

theorem one_fee (b : B.card = 78) (a : ∀ i, mass D i ≤ U)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r) (j i : Z) (d : i ≠ -j) :
    mass B j * (U - mass D i) + N ≤ 78*U := by
  have m : mass B j*lossAt D U i ≤ act B (lossAt D U) (i+j) := by
    rw [partition]
    apply le_trans _ (single_le_sum (f:=fun r => mass B r*lossAt D U (i+j-r))
      (fun _ _ => Nat.zero_le _) (mem_univ j))
    rw [add_sub_cancel_right]
  exact (Nat.add_le_add m (v (i+j) (by intro z;exact d (eq_neg_of_add_eq_zero_left z)))).trans_eq
    (balance b a _)

theorem sum_fee (b : B.card = 78) (a : ∀ i, mass D i ≤ U)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r) (t : D.card = T)
    (m : mass B j ≤ k+h) (s : ∀ i, i ≠ j → mass B i ≤ k) :
    78*U + 6*N ≤ 78*T + k*(7*U - T) + h*U := by
  have q := sum_le_sum (s:=univ.erase j) (fun i hi => Nat.mul_le_mul_right
    (lossAt D U (0-i)) (s i (mem_erase.mp hi).1))
  have p := Nat.mul_le_mul_right (lossAt D U (0-j)) m
  rw [add_mul] at p
  have step : act B (lossAt D U) 0 ≤ k*(∑ i, lossAt D U i)+h*U := by
    rw [partition,←reverse (lossAt D U) 0,mul_sum]
    rw [←sum_erase_add _ _ (mem_univ j),←sum_erase_add _ (fun i => k*lossAt D U (0-i)) (mem_univ j)]
    have e := Nat.mul_le_mul_left h (show lossAt D U (0-j) ≤ U from Nat.sub_le ..)
    omega
  have r := spent a
  rw [t] at r
  rw [show 7*U - T = ∑ i, lossAt D U i by omega]
  have l := (budget b v).1
  rw [t] at l
  have u := balance b a 0
  omega

theorem deposit (b : B.card=78) (a : ∀ i, i ≠ -j → k ≤ mass D i) :
    (78-mass B j)*k + mass B j*mass D (-j) ≤ ways B D 0 := by
  have q := sum_le_sum (s:=univ.erase j) (fun i hi => Nat.mul_le_mul_left (mass B i)
    (a (0-i) (by simpa using (mem_erase.mp hi).1)))
  rw [←sum_mul,erase_mass b] at q
  unfold ways
  rw [partition,←sum_erase_add _ _ (mem_univ j),zero_sub]
  exact Nat.add_le_add_right q _

#print axioms sum_fee
#print axioms deposit

end Last

end
end PrimeWindows.Gap.Extract.Modular
