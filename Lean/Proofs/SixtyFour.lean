module
public import PrimeShell
public import SmoothCost

@[expose] public section


/-! An explicit finite error estimate. Prime factors above 2^182 use
the variable order cutoff. High powers of smaller primes cost very
little, leaving the factorial tail with 22 steps. -/
namespace SingleBase.PrimeTickets
open Finset SieveKit ShiftTransfer ShiftTest ShiftTest.Facts Classical
noncomputable section

def smallRoots (N B : ℕ) :=
  ((Icc 1 B).filter (fun p => 1 < p)).biUnion fun p => multiples N (p^Nat.clog p (B*B))

def bigRoots (N B : ℕ) :=
  (Ioc B N).biUnion fun p => multiples N (p*p)

theorem small_price (N B : ℕ) : B*(smallRoots N B).card ≤ N := by
  have z : (Icc 1 B).filter (fun p => 1 < p) ⊆ Icc 1 B := filter_subset ..
  have s : ((Icc 1 B).filter (fun p => 1 < p)).card ≤ B :=
    (card_le_card z).trans (by simp)
  apply le_trans _ (union_cost (N:=N) (H:=B) (f:=fun p => p^Nat.clog p (B*B)) s
    (fun p hp => Nat.le_pow_clog (mem_filter.mp hp).2 _))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨p,h,t⟩ := mem_biUnion.mp hn
  exact mem_biUnion.mpr ⟨p,h,t⟩

theorem square_price {N j : ℕ} (size : N ≤ 2^j) (B : ℕ) :
    B*(bigRoots N B).card ≤ (j+1)*N := by
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans _ (block N j)
  apply le_trans _ (sum_le_sum_of_subset (f:=fun p => N/p)
    (show Ioc B N ⊆ Icc 1 (2^j) by
      intro i hi
      have := mem_Ioc.mp hi
      exact mem_Icc.mpr (by omega)))
  apply sum_le_sum
  intro p hp
  have h := (mem_Ioc.mp hp).1
  apply (Nat.mul_le_mul h.le (cost N (p*p))).trans
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem union64 {N B a K t : ℕ} (k : ℕ) {s : Screen} (test : usesTwo s)
    (size : N ≤ 2^(a+3*t)) (sq : B*B = 2^a) (pos : 0 < K) :
    (errs s N).card ≤ (shells N a K t).card +
      (smallRoots N B).card + (bigRoots N B).card +
      (PowerTail.tail (2^a) k N).card + (2^a)^k := by
  have sub : errs s N ⊆ shells N a K t ∪ smallRoots N B ∪ bigRoots N B ∪
      PowerTail.tail (2^a) k N ∪ Icc 1 ((2^a)^k) := by
    intro n hn
    obtain ⟨w,yes,bad⟩ := mem_filter.mp hn
    obtain ⟨l,h⟩ := mem_Ioc.mp w
    by_cases low : n ≤ (2^a)^k
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega,low⟩)
    apply mem_union_left
    by_cases sm : PowerTail.small (2^a) n
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,by omega,sm⟩)
    apply mem_union_left
    unfold PowerTail.small at sm
    push Not at sm
    obtain ⟨d,div,pp,gt⟩ := sm
    obtain ⟨p,r,pr,rp,rfl⟩ := (isPrimePow_nat_iff d).mp pp
    have dv := (dvd_pow_self p rp.ne').trans div
    by_cases big : 2^a < p
    · exact mem_union_left _ (mem_union_left _
        (catch_prime size pos l h (test n l yes) bad pr dv big))
    by_cases small : p ≤ B
    · have hi : B*B ≤ p^r := sq.le.trans gt.le
      have hit := (pow_dvd_pow p (Nat.clog_le_of_le_pow hi)).trans div
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,small⟩,pr.one_lt⟩,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,hit⟩⟩))
    have high : 2 ≤ r := by
      by_contra! low
      rw [show r=1 by omega,pow_one] at gt
      omega
    have hit : p*p ∣ n := by rw [← _root_.sq];exact (pow_dvd_pow p high).trans div
    have top := (Nat.le_of_dvd (show 0 < n by omega) dv).trans h
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨by omega,top⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,hit⟩⟩)
  have u := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add_right ((card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _)) _)) _))
  rwa [Nat.card_Icc,Nat.add_sub_cancel] at u

set_option exponentiation.threshold 8192

theorem errors64 {N : ℕ} {s : Screen} (test : usesTwo s)
    (low : 2^4095 ≤ N) (high : N ≤ 2^4097) :
    5*2^64*(errs s N).card ≤ 4*N := by
  have size : N ≤ 2^(182+3*1305) := high
  have c := union64 (k:=22) test size
    (by decide +kernel : 2^91*2^91 = (2:ℕ)^182) (Nat.two_pow_pos 61)
  have h := shells_price (N:=N) (by decide +kernel : (2^61)^3 ≤ 2*2^182) 1305
  have a := small_price N (2^91)
  have b := square_price high (2^91)
  have e := PowerTail.at182 N
  have m : 2^91*((2^182)^22) ≤ N := by
    exact le_trans (by decide +kernel) low
  omega

theorem pairs64 {x : ℕ} {s : Screen} (test : usesTwo s)
    (low : 2^4095 ≤ 2*x+2) (high : 2*x+2 ≤ 2^4097) (hx : 3 ≤ x) :
    5*2^63*(pairCount x s - T x) ≤ 4*(2*x+2) ∧
      (Pom.skipsThree s → 5*2^64*(pairCount x s - T x) ≤ 4*(2*x+2)) := by
  have a := errors64 test low high
  have b := Nat.sub_le_iff_le_add'.mpr (pair_bounds hx s).2
  exact ⟨by omega, fun skip => (Nat.mul_le_mul_left _ (Pom.unique_count hx s skip)).trans a⟩

#print axioms union64
#print axioms errors64
#print axioms pairs64

end
end SingleBase.PrimeTickets
