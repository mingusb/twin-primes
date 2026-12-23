module
public import Gap156

@[expose] public section


/-! A finite omission calculus for arbitrary input sets.
The simultaneous deletion argument is Ahmad, Hexagon 2612.03963v1, Lemma 4.
The moduli need not be primes for this part. -/
namespace PrimeWindows.Gap.Extract
open Finset

def misses (H : Finset ℕ) (p : ℕ) := ∃ r < p, ∀ x ∈ H, x % p ≠ r

def slice (S : Finset ℕ) (p r : ℕ) := S.filter fun x => x % p = r

def light (S : Finset ℕ) (p : ℕ) :=
  S.filter fun x => (slice S p (x%p)).card ≤ S.card / p

def mass (m p : ℕ) := (m / p) * ((m / p + 1)*p - m)

theorem one (S : Finset ℕ) {p : ℕ} (h : 0 < p) :
    ∃ r < p, (slice S p r).card ≤ S.card / p := by
  have z : S.card < (range p).card * (S.card / p + 1) := by
    rw [card_range, mul_add, mul_one]
    have := Nat.mod_lt S.card h
    have := Nat.mod_add_div S.card p
    omega
  by_contra! fail
  have e : S.card = ∑ r ∈ range p, (slice S p r).card :=
    card_eq_sum_card_fiberwise (f := (· % p)) fun x _ => mem_range.mpr (Nat.mod_lt x h)
  have small := sum_le_sum (s := range p) (f := fun _ => S.card / p + 1)
    (g := fun r => (slice S p r).card) (fun r hr => fail r (mem_range.mp hr))
  rw [sum_const, smul_eq_mul, ← e] at small
  exact z.not_ge small

theorem light_count (S : Finset ℕ) {p : ℕ} (h : 0 < p)
    (full : ∀ r < p, S.card / p ≤ (slice S p r).card) :
    mass S.card p ≤ (light S p).card := by
  let a := S.card/p
  have count (U : Finset ℕ) : ∑ r ∈ range p, (slice U p r).card = U.card :=
    (card_eq_sum_card_fiberwise (s := U) (t := range p) (f := (· % p))
      fun x _ => mem_range.mpr (Nat.mod_lt x h)).symm
  have b (r : ℕ) (hr : r ∈ range p) :
      a * (a+1) ≤ a * (slice S p r).card + (slice (light S p) p r).card := by
    have l : a ≤ (slice S p r).card := full r (mem_range.mp hr)
    rcases l.eq_or_lt with e | e
    · have sub : slice S p r ⊆ slice (light S p) p r := by
        intro x hx
        obtain ⟨u,v⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,by rw [v]; exact e.symm.le⟩,v⟩
      rw [mul_add, mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_left a l) (l.trans (card_le_card sub))
    · exact (Nat.mul_le_mul_left a e).trans (Nat.le_add_right ..)
  have total := sum_le_sum b
  rw [sum_const,smul_eq_mul,card_range,sum_add_distrib,← mul_sum,count S,count (light S p)] at total
  change a * ((a+1)*p - S.card) ≤ _
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  rw [← mul_assoc,mul_comm _ p,add_comm (light S p).card]
  exact total

theorem remove_pair {S : Finset ℕ} {p q r t m : ℕ} (hr : r < p) (ht : t < q)
    (cost : (slice S p r ∪ slice S q t).card + 1 ≤ m) :
    ∃ U ⊆ S, misses U p ∧ misses U q ∧ S.card + 1 ≤ U.card + m := by
  let A := slice S p r ∪ slice S q t
  have sub : A ⊆ S := union_subset (filter_subset ..) (filter_subset ..)
  refine ⟨S \ A, sdiff_subset, ⟨r,hr,?_⟩,⟨t,ht,?_⟩,?_⟩
  · intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hx'⟩))
  · intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hx'⟩))
  · change A.card + 1 ≤ m at cost
    have := card_sdiff_add_card_eq_card sub
    omega

theorem clash (S U : Finset ℕ) (pos : ∀ p ∈ U, 0 < p) (two : 2 ≤ U.card)
    (budget : S.card < ∑ p ∈ U, mass S.card p) :
    ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ ∃ V ⊆ S, misses V p ∧ misses V q ∧
      S.card + 1 ≤ V.card + (S.card / p + S.card / q) := by
  by_cases H : ∀ p ∈ U, ∀ r < p, S.card / p ≤ (slice S p r).card
  · have meet : ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ (light S p ∩ light S q).Nonempty := by
      by_contra! sep
      have dis : (U : Set ℕ).PairwiseDisjoint (light S) := by
        intro p hp q hq ne
        exact disjoint_left.mpr fun x hx hy =>
          (not_nonempty_iff_eq_empty.mpr (sep p hp q hq ne)) ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
      have sub : U.biUnion (light S) ⊆ S := by
        intro x hx
        obtain ⟨_,_,hm⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hm).1
      have := card_le_card sub
      rw [card_biUnion dis] at this
      exact budget.not_ge ((sum_le_sum fun p hp => light_count S (pos p hp) (H p hp)).trans this)
    obtain ⟨p,hp,q,hq,ne,x,hx⟩ := meet
    obtain ⟨i,j⟩ := mem_inter.mp hx
    obtain ⟨a,b⟩ := mem_filter.mp i
    have c := (mem_filter.mp j).2
    refine ⟨p,hp,q,hq,ne,remove_pair (Nat.mod_lt x (pos p hp)) (Nat.mod_lt x (pos q hq)) ?_⟩
    have z : 0 < (slice S p (x%p) ∩ slice S q (x%q)).card :=
      card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨a,rfl⟩,mem_filter.mpr ⟨a,rfl⟩⟩⟩
    have := card_union_add_card_inter (slice S p (x%p)) (slice S q (x%q))
    omega
  · push Not at H
    obtain ⟨p,hp,r,hr,c⟩ := H
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (U.erase p).card by rw [card_erase_of_mem hp]; omega)
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    obtain ⟨t,ht,b⟩ := one S (pos q hq)
    refine ⟨p,hp,q,hq,ne.symm,remove_pair hr ht ?_⟩
    have := card_union_le (slice S p r) (slice S q t)
    omega

end PrimeWindows.Gap.Extract
