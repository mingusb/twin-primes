module
public import PrimeTickets
public import WheelTail

@[expose] public section


/-! Apply the sharper moment only to composites passing the base-two
and mod-three screens. No distribution or independence estimates. -/
namespace SingleBase.PrimeTickets
open Finset SieveKit ShiftTransfer ShiftTest ShiftTest.Facts
noncomputable section

def grow (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => let b := grow a k; b+b/7

theorem modest (N : ℕ) {a : ℕ} (p : 0 < a) (k : ℕ) :
    a ≤ grow a k ∧ 7 * bill N a (grow a k) ≤ k*(2*N) := by
  induction k with
  | zero => simp [bill,slice,grow]
  | succ k ih =>
    have t : grow a k ≤ grow a (k+1) := by simp only [grow]; omega
    refine ⟨ih.1.trans t,?_⟩
    rw [← join N ih.1 t,mul_add,Nat.succ_mul k]
    apply Nat.add_le_add ih.2
    apply Nat.le_of_mul_le_mul_left _ (p.trans_le ih.1)
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left 7 (several N t)).trans
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    simp only [grow]; omega

theorem ten (N : ℕ) : bill N 42 4096 ≤ 10*N := by
  have v := (modest N (by decide : 0 < 42) 35).2
  rw [← join N (by decide : 42 ≤ 4096) (by decide +kernel : 4096 ≤ grow 42 35)] at v
  omega

theorem screened {s : Screen} (test : usesTwo s) (skip : Pom.skipsThree s)
    {n N : ℕ} (h : n ∈ errs s N) : WheelMoments.clear n := by
  obtain ⟨w,yes,_⟩ := mem_filter.mp h
  have l := (mem_Ioc.mp w).1
  refine ⟨?_,skip n l yes⟩
  intro div
  have bad := Nat.ModEq.of_dvd div (test n l yes)
  exact absurd ((Nat.modEq_zero_iff_dvd.mpr
    (dvd_pow_self 2 (by omega : n-1 ≠ 0))).symm.trans bad)
    (by decide : ¬(0:ℕ) ≡ 1 [MOD 2])

theorem wheel_union {s : Screen} (test : usesTwo s) (skip : Pom.skipsThree s) {N j H a : ℕ} (size : N ≤ 2^j)
    (cut : 2^a ≤ H) (m : ℕ) :
    (errs s N).card ≤ (shortSet N H).card + (large N H a j).card +
      ((WheelMoments.many N (m+1)).card + (H^3)^m) := by
  have sub : errs s N ⊆ shortSet N H ∪ large N H a j ∪
      (WheelMoments.many N (m+1) ∪ Icc 1 ((H^3)^m)) := by
    intro n hn
    have ok := screened test skip hn
    obtain ⟨w,yes,bad⟩ := mem_filter.mp hn
    obtain ⟨l,h⟩ := mem_Ioc.mp w
    by_cases big : ∃ p ∈ n.primeFactors, H^3 ≤ p^n.factorization p
    · obtain ⟨p,pr,f⟩ := big
      exact mem_union_left _ (detect size cut l h (test n l yes) bad pr f)
    apply mem_union_right
    by_cases many : m+1 ≤ n.primeFactors.card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,ok⟩,many⟩)
    push Not at big
    apply mem_union_right
    apply mem_Icc.mpr
    refine ⟨by omega,?_⟩
    calc
      n = _ := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
      _ ≤ (H^3)^n.primeFactors.card := prod_le_pow_card _ _ _ fun p hp => (big p hp).le
      _ ≤ _ := Nat.pow_le_pow_right (pow_pos ((Nat.two_pow_pos a).trans_le cut) 3) (by omega)
  have e := (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  rwa [Nat.card_Icc,Nat.add_sub_cancel] at e

theorem wheel_four {N H a j m L M c d U : ℕ} {s : Screen}
    (test : usesTwo s) (skip : Pom.skipsThree s) (size : N ≤ 2^j) (cut : 2^a ≤ H)
    (long : bill N a j ≤ L*N)
    (many : M*(WheelMoments.many N (m+1)).card ≤ U*N) (pos : 0 < M)
    (fits : d * (M*((1+L)*N) + (H*(U*N)+M*(H*(H^3)^m))) ≤ M*(H*(c*N))) :
    d*(errs s N).card ≤ c*N := by
  have bound := (price N H a j).trans long
  have sh := short_cost N H
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M*H from
    Nat.mul_pos pos ((Nat.two_pow_pos a).trans_le cut))
  rw [mul_left_comm (M*H) d,mul_assoc M H (c*N)]
  apply le_trans _ fits
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_left _ (wheel_union test skip size cut m)).trans
  rw [mul_add,mul_add (M*H) (WheelMoments.many _ _).card, mul_assoc M H, mul_add H,
    one_add_mul (L:ℕ),mul_comm M H,mul_assoc H M,mul_comm H M,mul_assoc M H]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add sh bound))
    (Nat.add_le_add (Nat.mul_le_mul_left _ many) le_rfl)

set_option exponentiation.threshold 8192

theorem wheel_errors4096 {N : ℕ} {s : Screen} (size : N = 2^4096) (test : usesTwo s) (skip : Pom.skipsThree s) :
    2^42 * (errs s N).card ≤ 6*N := by
  apply wheel_four (H:=93*2^37) test skip size.le (by decide) (ten N)
    (WheelMoments.tail_cost 5 32 (by decide) size.le)
    (by decide)
  rw [size]
  decide +kernel

theorem wheel_pairs4096 {X : ℕ} {s : Screen} (size : 2*X+2 = 2^4096) (hx : 3 ≤ X)
    (test : usesTwo s) (skip : Pom.skipsThree s) :
    2^42 * (pairCount X s - T X) ≤ 6*(2*X+2) :=
  (Nat.mul_le_mul_left _ (Pom.unique_count hx s skip)).trans (wheel_errors4096 size test skip)


#print axioms wheel_four
#print axioms wheel_pairs4096
end
end SingleBase.PrimeTickets
