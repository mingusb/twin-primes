module
public import OrderMass

@[expose] public section


/-! The broad convention of Li and Pomerance (2026).
A and n need not be coprime. Cancel their gcd before looking
at prime factors of the remaining part of n. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

def rejects (A N : ℕ) := (Icc 2 N).filter fun n : ℕ =>
  ¬ n.Prime ∧ A^n ≡ A [MOD n]

def smallPart (A N H : ℕ) :=
  A.divisors.biUnion fun t => (Icc 1 (min (N/t) (N/H))).image fun r => t*r

def basePrimes (A H : ℕ) := (Icc 1 H).biUnion (factors A)
def shortPart (A N H : ℕ) :=
  (basePrimes A H).biUnion fun p => multiples N (firstPower H p)
def longPart (A N H j : ℕ) :=
  (Icc 1 (2^j)).biUnion fun p =>
    (Icc 1 (N/p/H)).image fun i => (period A p*i+1)*p

theorem short_sum {A N H j : ℕ} (size : A ≤ 2^j) (hp : 0 < H) :
    H*(shortPart A N H).card ≤ j*N := by
  have count : (basePrimes A H).card ≤ j*H^2 := by
    apply (card_biUnion_le_card_mul _ _ (j*H) (fun d h => (base_budget size d).trans
      (Nat.mul_le_mul_left j (mem_Icc.mp h).2))).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← mul_assoc,pow_two,←pow_two,←pow_succ]
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_card_nsmul _ _ N (fun p h => ?_)).trans
  · rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right N count).trans (le_of_eq (by ring))
  · obtain ⟨_,_,h⟩ := mem_biUnion.mp h
    have pr := (Nat.mem_primeFactors.mp h).1
    apply (Nat.mul_le_mul_left _ (cost N (firstPower H p))).trans
    exact (Nat.mul_le_mul_right _ (show H^3 ≤ firstPower H p from
      Nat.le_pow_clog pr.one_lt _)).trans (Nat.mul_div_le _ _)

theorem long_sum (A N H j : ℕ) :
    H*(longPart A N H j).card ≤ (j+1)*N := by
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans _ (block N j)
  refine sum_le_sum fun p _ => ?_
  apply (Nat.mul_le_mul_left _ (card_image_le (f:=fun i => (period A p*i+1)*p))).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.mul_div_le _ _

theorem clears {A n : ℕ} (hn : 1 < n) (test : A^n ≡ A [MOD n]) :
    period A (n / n.gcd A) ∣ n-1 := by
  have eq : A^(n-1) * A ≡ 1 * A [MOD n] := by
    rw [← pow_succ,Nat.sub_add_cancel hn.le,one_mul]
    exact test
  have t := Nat.ModEq.cancel_right_div_gcd (by omega : 0 < n) eq
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr t
  push_cast at e
  exact orderOf_dvd_of_pow_eq_one e

theorem catch_prime {A H N n j p : ℕ} (ha : 1 < A) (hp : 0 < H) (hi : N ≤ 2^j)
    (hn : 1 < n) (hn' : n ≤ N) (pr : p.Prime) (dv : p ∣ n) (bad : ¬ n.Prime)
    (top : H^3 ≤ p) (e : period A p ∣ n-1) :
    n ∈ shortPart A N H ∪ longPart A N H j := by
  have pd := Nat.le_of_dvd (by omega : 0 < n) dv
  have op := Nat.pos_of_dvd_of_pos e (by omega : 0 < n-1)
  have v := ord_factor ha pr op rfl
  rcases le_total (period A p) H with sm|lg
  · apply mem_union_left
    have t : firstPower H p ∣ n := by
      apply Dvd.dvd.trans _ dv
      have b := Nat.clog_le_of_le_pow (show H^3 ≤ p^1 from by simpa using top)
      exact (pow_dvd_pow p b).trans (by simp)
    exact mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨op,sm⟩,v.1⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hn.le,hn'⟩,t⟩⟩
  apply mem_union_right
  obtain ⟨q,eq⟩ := dv
  have qp : 1 < q := by
    have := Nat.pos_of_mul_pos_left (show 0 < p*q by omega)
    have : q ≠ 1 := fun a => bad (by rw [eq,a,mul_one]; exact pr)
    omega
  have congr (a : ℕ) (pos : 1 ≤ a) : period A p ∣ a-1 ↔ 1 ≡ a [MOD period A p] :=
    (Nat.modEq_iff_dvd' pos).symm
  have a := (congr p pr.pos).mp v.2
  have b := (congr n hn.le).mp e
  rw [eq] at b
  have c : period A p ∣ q-1 := (congr q qp.le).mpr (b.trans (by
    have i := a.symm.mul_right q
    simpa only [one_mul] using i))
  refine mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨pr.pos,pd.trans (hn'.trans hi)⟩,?_⟩
  refine mem_image.mpr ⟨(q-1)/period A p,mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd (by omega) c) op,?_⟩,?_⟩
  · have r : q ≤ N/p := (Nat.le_div_iff_mul_le pr.pos).mpr
      (by rw [mul_comm,←eq];exact hn')
    exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans r)).trans (Nat.div_le_div_left lg hp)
  rw [Nat.mul_div_cancel' c,Nat.sub_add_cancel (by omega : 1 ≤ q),mul_comm,←eq]

end
end SingleBase.Pom
