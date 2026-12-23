module
public import CombinedBudget
public import DivisorLimit

@[expose] public section


/-! Bound the cost of large orders by counting prime moduli.
A modulus of order at least H is larger than H. The prime budget
from the divisor sieve bounds the contribution of each band independently.
This permits arbitrary integer H, and keeps the moment estimate separate. -/
namespace SingleBase.PrimeTickets
open Finset SieveKit ShiftTransfer ShiftTest ShiftTest.Facts
noncomputable section

def slice (a b : ℕ) := (Ioc (2^a) (2^b)).filter Nat.Prime
def bill (N a b : ℕ) := ∑ p ∈ slice a b, N/p

theorem join (N : ℕ) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    bill N a b + bill N b c = bill N a c := by
  unfold bill slice
  rw [sum_filter,sum_filter,sum_filter]
  exact sum_Ioc_consecutive _ (Nat.pow_le_pow_right (by decide : 0 < 2) ab)
    (Nat.pow_le_pow_right (by decide : 0 < 2) bc)

theorem one (N k : ℕ) : k * bill N k (k+1) ≤ 2*N := by
  have eq : slice k (k+1) = primes (2^k) := by
    rw [slice,primes,band,pow_succ,mul_comm]
  rw [bill,eq]
  have sum := sum_le_card_nsmul (primes (2^k)) (fun p => N/p) (N/2^k)
    (fun p hp => Nat.div_le_div_left (inside.mp (mem_filter.mp hp).1).1.le (Nat.two_pow_pos k))
  rw [smul_eq_mul] at sum
  apply (Nat.mul_le_mul_left k sum).trans
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ (DivisorLimit.prime_budget (le_refl (2^k)))).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem several (N : ℕ) {a b : ℕ} (ab : a ≤ b) :
    a * bill N a b ≤ (b-a)*(2*N) := by
  induction b, ab using Nat.le_induction with
  | base => simp [bill,slice]
  | succ b ab ih =>
    rw [← join N ab (Nat.le_succ b),mul_add,Nat.succ_sub ab,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.mul_le_mul_right _ ab).trans (one N b))

theorem groups (N r m : ℕ) : bill N (2^r) (2^(r+m)) ≤ m*(2*N) := by
  induction m with
  | zero => simp [bill,slice]
  | succ m ih =>
    have p := Nat.two_pow_pos (r+m)
    have step : 2^(r+m+1) - 2^(r+m) = 2^(r+m) := by rw [pow_succ];omega
    have h := several N (show 2^(r+m) ≤ 2^(r+m+1) by omega)
    rw [step] at h
    rw [← join N (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right r m))
      (show 2^(r+m) ≤ 2^(r+m.succ) by change 2^(r+m) ≤ 2^(r+m+1);omega),Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.le_of_mul_le_mul_left h p)

def large (N H a j : ℕ) := (slice a j).biUnion (stepSet N H)

theorem price (N H a j : ℕ) : H * (large N H a j).card ≤ bill N a j := by
  unfold large
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  apply (Nat.mul_le_mul_left _ (card_image_le (f:=fun i => (ord p*i+1)*p))).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.mul_div_le _ _

theorem detect {j N n p H a : ℕ} (size : N ≤ 2^j) (cut : 2^a ≤ H)
    (low : 3 < n) (high : n ≤ N) (test : baseTwo n) (bad : ¬ n.Prime)
    (hp : p ∈ n.primeFactors) (big : H^3 ≤ p^n.factorization p) :
    n ∈ shortSet N H ∪ large N H a j := by
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  have top := Nat.le_of_dvd (show 0 < n by omega) dv
  obtain ⟨q,eq⟩ := dv
  rw [mul_comm] at eq
  have qpos : 1 < q := by
    have := Nat.pos_of_mul_pos_right (show 0 < q*p by omega)
    have h : q ≠ 1 := by
      intro e
      rw [e,one_mul] at eq
      exact bad (eq.symm ▸ pr)
    omega
  have order : ord p ∣ q-1 :=
    orderOf_dvd_of_pow_eq_one (lower_mod_factor (a:=2) qpos pr (eq ▸ test))
  have op := Nat.pos_of_dvd_of_pos order (show 0 < q-1 by omega)
  have o : Pom.period 2 p = ord p := by simp [Pom.period,ord]
  obtain ⟨fac,div⟩ := Pom.ord_factor (by decide : 1 < 2) pr op o
  rcases le_total (ord p) H with e|e
  · apply mem_union_left
    have hit : firstPower H p ∣ n :=
      (pow_dvd_pow p (Nat.clog_le_of_le_pow big)).trans (Nat.ordProj_dvd n p)
    exact mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨ord p,mem_Icc.mpr ⟨op,e⟩,fac⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,high⟩,hit⟩⟩
  apply mem_union_right
  have below := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) div
  have last : q ≤ N/p := (Nat.le_div_iff_mul_le pr.pos).mpr (eq.symm.le.trans high)
  have sub : N/p/ord p ≤ N/p/H := Nat.div_le_div_left e ((Nat.two_pow_pos a).trans_le cut)
  refine mem_biUnion.mpr ⟨p,mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by omega,top.trans (high.trans size)⟩,pr⟩,?_⟩
  refine mem_image.mpr ⟨(q-1)/ord p,mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd (by omega) order) op,?_⟩,?_⟩
  · exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans last)).trans sub
  rw [Nat.mul_div_cancel' order,Nat.sub_add_cancel (by omega : 1 ≤ q),← eq]

theorem union {s : Screen} (test : usesTwo s) {N j H a : ℕ} (size : N ≤ 2^j)
    (cut : 2^a ≤ H) (m : ℕ) :
    (errs s N).card ≤ (shortSet N H).card + (large N H a j).card +
      ((manyFactors N (m+1)).card + (H^3)^m) := by
  have sub : errs s N ⊆ shortSet N H ∪ large N H a j ∪
      (manyFactors N (m+1) ∪ Icc 1 ((H^3)^m)) := by
    intro n hn
    obtain ⟨w,yes,bad⟩ := mem_filter.mp hn
    obtain ⟨l,h⟩ := mem_Ioc.mp w
    by_cases big : ∃ p ∈ n.primeFactors, H^3 ≤ p^n.factorization p
    · obtain ⟨p,pr,f⟩ := big
      exact mem_union_left _ (detect size cut l h (test n l yes) bad pr f)
    apply mem_union_right
    by_cases many : m+1 ≤ n.primeFactors.card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,many⟩)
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

#print axioms groups
#print axioms union
end
end SingleBase.PrimeTickets
