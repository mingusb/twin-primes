module
public import VariableBase

@[expose] public section


/-! The intermediate divisor from Pomerance (1981), (8)–(10).
Do not assume a pseudoprime is squarefree. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open ShiftTest.Facts ShiftTransfer SieveKit

theorem middle {n H N : ℕ} (nz : 0 < n) (h : H ≤ N) (b : N < n*H)
    (sm : ∀ p ∈ n.primeFactors, p < H^3) :
    ∃ d, d ∣ n ∧ d*H ≤ N ∧ N < d*H^4 := by
  let S := n.divisors.filter (fun d => d*H ≤ N)
  have hs : S.Nonempty := ⟨1,mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _,nz.ne'⟩,by simpa using h⟩⟩
  let d := S.max' hs
  obtain ⟨a,cap⟩ := mem_filter.mp (S.max'_mem hs)
  have dn : d ∣ n := (Nat.mem_divisors.mp a).1
  have dp := Nat.pos_of_dvd_of_pos dn nz
  refine ⟨d,dn,cap,?_⟩
  have ne : n / d ≠ 1 := by
    intro e
    have w := Nat.mul_div_cancel' dn
    rw [e,mul_one] at w
    exact b.not_ge (w ▸ cap)
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd ne
  have dd : d*p ∣ n := by
    simpa only [Nat.mul_div_cancel' dn] using mul_dvd_mul_left d dv
  have lt : N < d*p*H := by
    by_contra! f
    have k : d*p ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dd,nz.ne'⟩,f⟩
    exact (show d < d*p by nlinarith [pr.one_lt]).not_ge (S.le_max' _ k)
  have tiny := sm p (Nat.mem_primeFactors.mpr ⟨pr,(dvd_mul_left _ _).trans dd,nz.ne'⟩)
  rw [show (4:ℕ) = 3+1 by rfl, pow_succ,← mul_assoc]
  exact lt.trans_le (Nat.mul_le_mul_right H (Nat.mul_le_mul_left _ tiny.le))

def column (A N d : ℕ) :=
  (Icc 1 N).filter (fun n => d ∣ n ∧ period A d ∣ n-1)

theorem col_cost {A N d : ℕ} (hd : 0 < d) (hp : 0 < period A d) :
    (column A N d).card ≤ N/(d * period A d)+1 := by
  let q := d * period A d
  have qp : 0 < q := Nat.mul_pos hd hp
  have uniq {a b} (ha : a ∈ column A N d) (hb : b ∈ column A N d)
      (h : a/q = b/q) : b ≤ a := by
    obtain ⟨ha,da,ma⟩ := mem_filter.mp ha
    obtain ⟨_,db,mb⟩ := mem_filter.mp hb
    by_contra! v
    have ap := (mem_Icc.mp ha).1
    have c : d.Coprime (period A d) := Nat.Coprime.of_dvd da ma
      ((Nat.coprime_self_sub_right ap).mpr (Nat.coprime_one_right _))
    have dv : q ∣ b-a := by
      apply c.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub db da)
      rw [show b-a = (b-1)-(a-1) by omega]
      exact Nat.dvd_sub mb ma
    have bh := Nat.lt_div_mul_add (a:=b) qp
    rw [← h] at bh
    have := Nat.div_mul_le_self a q
    have := Nat.le_of_dvd (show 0 < b-a by omega) dv
    omega
  rw [← card_range (N/(d*period A d)+1)]
  refine card_le_card_of_injOn (fun n => n/q) ?_
    (fun _ ha _ hb eq => le_antisymm (uniq hb ha eq.symm) (uniq ha hb eq))
  exact fun _ hn => mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))

def middleSet (A N H : ℕ) :=
  (Icc 1 (N/H)).filter fun d => N < d*H^4 ∧ 0 < period A d ∧ period A d ≤ N

def middleUnion (A N H : ℕ) := (middleSet A N H).biUnion (column A N)

theorem place {A N j H : ℕ} (ha : 1 < A)
    (size : N ≤ 2^j) (hp : 0 < H) (hn : H ≤ N) :
    rejects A N ⊆ shortPart A N H ∪ longPart A N H j ∪
      (smallPart A N H ∪ middleUnion A N H) := by
  intro n h
  obtain ⟨w,bad,test⟩ := mem_filter.mp h
  obtain ⟨l,r⟩ := mem_Icc.mp w
  have lp : 0 < n := by omega
  let t := n.gcd A
  let v := n/t
  have qt : t ∣ n := Nat.gcd_dvd_left _ _
  have pt : 0 < t := Nat.pos_of_dvd_of_pos qt lp
  have eq : t*v = n := Nat.mul_div_cancel' qt
  have vp : 0 < v := Nat.div_pos (Nat.le_of_dvd lp qt) pt
  have vn : v ∣ n := Nat.div_dvd_of_dvd qt
  have ords : period A v ∣ n-1 := clears l test
  by_cases big : ∃ p ∈ v.primeFactors, H^3 ≤ p
  · obtain ⟨p,e,g⟩ := big
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp e
    exact mem_union_left _ (catch_prime ha hp size l r pr (dv.trans vn)
      bad g ((ord_dvd dv).trans ords))
  apply mem_union_right
  by_cases lo : v*H ≤ N
  · apply mem_union_left
    refine mem_biUnion.mpr ⟨t,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by omega⟩,?_⟩
    exact mem_image.mpr ⟨v,mem_Icc.mpr ⟨vp,le_min
      ((Nat.le_div_iff_mul_le pt).mpr (by rw [mul_comm,eq];exact r))
      ((Nat.le_div_iff_mul_le hp).mpr lo)⟩,eq⟩
  push Not at big lo
  obtain ⟨d,dv,b,c⟩ := middle vp hn lo big
  have k := (ord_dvd dv).trans ords
  have kpos := Nat.pos_of_dvd_of_pos k (show 0 < n-1 by omega)
  have khi := Nat.le_of_dvd (show 0 < n-1 by omega) k
  apply mem_union_right
  refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv vp,
    (Nat.le_div_iff_mul_le hp).mpr b⟩,c,kpos,by omega⟩,?_⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,r⟩,dv.trans vn,k⟩

end
end SingleBase.Pom
