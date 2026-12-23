import ProductGrowth
import FixedSmall

/-! An elementary smooth-number estimate. W(x) consists of integers at
most x with all their prime factors on the list. Count the ways to
multiply an element of W(x/Y) by one large prime at most Y. Each output
can be counted only once per large prime divisor. -/
namespace ShiftTest.Facts.Products
open Finset Fixed
noncomputable section

def bandPrimes (k : ℕ) :=
  (smallPrimes (2^(2*k))).filter fun p => 2^k ≤ p

theorem eight {k : ℕ} (hk : 6 ≤ k) : 8*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn h => rw [pow_succ]; omega

theorem band_supply {k : ℕ} (hk : 6 ≤ k) :
    2^(2*k) ≤ 8*k*(bandPrimes k).card := by
  have sub : smallPrimes (2^(2*k)) ⊆ bandPrimes k ∪ range (2^k) := by
    intro p hp
    rcases le_or_gt (2^k) p with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right _ (mem_range.mpr h)
  have cnt := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at cnt
  have first := (many_primes (show 0 < 2*k by omega)).trans (Nat.mul_le_mul_left _ cnt)
  have second : 8*k*2^k ≤ 2^(2*k) :=
    (Nat.mul_le_mul_right _ (eight hk)).trans_eq (by rw [two_mul, pow_add])
  linarith only [first,second]

theorem grow {bs : List ℕ} {x k J : ℕ} (cap : x ≤ 2^J)
    (full : Covers bs (2^(2*k))) :
    k*((bandPrimes k).card*(words bs (x/2^(2*k))).card) ≤ J*(words bs x).card := by
  let S := bandPrimes k ×ˢ words bs (x/2^(2*k))
  let f : ℕ × ℕ → ℕ := fun u => u.1*u.2
  have map : Set.MapsTo f S (words bs x) := by
    rintro ⟨p,a⟩ h
    obtain ⟨hp,ha⟩ := mem_product.mp h
    obtain ⟨r,pr⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨i,s⟩ := mem_filter.mp ha
    obtain ⟨ap,al⟩ := mem_Icc.mp i
    have bound := Nat.le_of_lt_succ (mem_range.mp r)
    change Nat.Prime p at pr
    change p*a ∈ words bs x
    apply mem_filter.mpr
    constructor
    · exact mem_Icc.mpr ⟨Nat.mul_pos pr.pos ap,
        (Nat.mul_le_mul bound al).trans (Nat.mul_div_le x _)⟩
    rw [Nat.primeFactors_mul pr.ne_zero (by omega), pr.primeFactors, union_subset_iff]
    exact ⟨singleton_subset_iff.mpr (List.mem_toFinset.mpr (full p pr bound)),s⟩
  have fibers (n : ℕ) (hn : n ∈ words bs x) :
      k*(S.filter fun u => f u = n).card ≤ J := by
    obtain ⟨pos,le⟩ := mem_Icc.mp (mem_filter.mp hn).1
    apply le_trans _ (bounded_factors (L:=k) (le.trans cap))
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨p,a⟩ h
      obtain ⟨m,e⟩ := mem_filter.mp h
      obtain ⟨r,t⟩ := mem_filter.mp (mem_product.mp m).1
      have pr := (mem_filter.mp r).2
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,⟨a,e.symm⟩,by omega⟩,t⟩
    · rintro ⟨p,a⟩ h ⟨q,b⟩ i e
      change p = q at e
      subst q
      obtain ⟨m,ea⟩ := mem_filter.mp h
      have pr := (mem_filter.mp (mem_filter.mp (mem_product.mp m).1).1).2
      have eq : p*a = p*b := ea.trans (mem_filter.mp i).2.symm
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pr.pos eq)
  rw [← card_product,card_eq_sum_card_fiberwise map,mul_sum]
  simpa only [smul_eq_mul,mul_comm J] using sum_le_card_nsmul _ _ _ fibers

theorem step {bs : List ℕ} {x k J : ℕ} (cap : x ≤ 2^J)
    (hk : 6 ≤ k) (full : Covers bs (2^(2*k))) :
    2^(2*k)*(words bs (x/2^(2*k))).card ≤ 8*J*(words bs x).card := by
  apply (Nat.mul_le_mul_right _ (band_supply hk)).trans
  linarith only [grow cap full]

theorem all_words {bs : List ℕ} {x Y : ℕ} (h : x ≤ Y) (full : Covers bs Y) :
    (words bs x).card = x := by
  have e : words bs x = Icc 1 x := by
    refine filter_true_of_mem ?_
    intro a ha p hp
    obtain ⟨l,r⟩ := mem_Icc.mp ha
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    exact List.mem_toFinset.mpr (full _ pr (((Nat.le_of_dvd l d).trans r).trans h))
  rw [e,Nat.card_Icc,Nat.add_sub_cancel]

end
end ShiftTest.Facts.Products
