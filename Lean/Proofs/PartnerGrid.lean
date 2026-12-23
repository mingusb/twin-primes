module
public import PartnerPower
public import SparseBound

@[expose] public section


/-! A dictionary of size N covers the entire second-factor range,
even when the first factor is confined by a much smaller exponent.
The number and choice of bases can vary with the input bound. -/
namespace PrimeWindows.Benchmark.Grid
open Finset FactorRange ShiftTest.Facts ShiftTest.Facts.Fixed Classical
noncomputable section
variable {k : ℕ} (A : Basis k)

def products (N M : ℕ) :=
  (Icc 1 N).filter fun n => ∃ r q : ℕ,
    1 < r ∧ r < q ∧ q.Prime ∧ r*q = n ∧ r ≤ M ∧ period A q ∣ r-1

theorem one_grid {N D : ℕ} (cap : N ≤ (D+1)^k) (L M : ℕ) :
    L * (lines A M (sieve A L N)).card ≤ (A.bits*D+2)*M := by
  have nw : 0 < (dictionary A D).card := by rw [dictionary_card]; positivity
  have room : L * (sieve A L N).card ≤ 2*(dictionary A D).card := by
    rw [dictionary_card]
    exact (sieve_card A _ _).trans (Nat.mul_le_mul_left _ cap)
  exact RemainderPairs.allowance nw (dictionary_size A D) (sieved A) (line A M)
    (fun r h => price A (sieved A r h).1 (mem_filter.mp h).2.2 D M) room

theorem cover {N D : ℕ} (cap : N ≤ (D+1)^k) (L M : ℕ) :
    L * (products A N M).card ≤ L*(2^L)^2 + (A.bits*D+2)*M := by
  let low := Icc 1 ((2^L)^2)
  have sub : products A N M ⊆ low ∪ lines A M (sieve A L N) := by
    intro n hn
    obtain ⟨i,r,q,hr,lt,hq,eq,m,dv⟩ := mem_filter.mp hn
    obtain ⟨l,u⟩ := mem_Icc.mp i
    rcases lt_or_ge q (2^L) with a|a
    · refine mem_union_left _ (mem_Icc.mpr ⟨l,?_⟩)
      rw [← eq,sq]
      exact Nat.mul_le_mul (lt.trans a).le a.le
    have hp := Nat.pos_of_dvd_of_pos dv (Nat.sub_pos_of_lt hr)
    have big : q ≤ N := (Nat.le_mul_of_pos_left q (by omega : 0 < r)).trans (eq.le.trans u)
    have member : q ∈ sieve A L N :=
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨big,hq⟩,a,hp⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨q,member,mem_image.mpr
      ⟨(r-1)/period A q,mem_Icc.mpr ⟨?_,?_⟩,?_⟩⟩)
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) dv) hp
    · exact Nat.div_le_div_right (by omega)
    · rw [Nat.div_mul_cancel dv,Nat.sub_add_cancel (by omega),eq]
  apply (Nat.mul_le_mul_left L ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [mul_add,show low.card = (2^L)^2 by unfold low; rw [Nat.card_Icc,Nat.add_sub_cancel]]
  exact Nat.add_le_add_left (one_grid A cap L M) _

theorem partner {u v x M : ℕ} (sep : u < v) (size : FactorRange.root u v x ≤ M)
    {bs : List ℕ} (listed : tests A bs) :
    (survivors u v x bs \ twins x).card ≤ (products A (x+2) M).card := by
  apply card_le_card_of_injOn (fun p => p+2)
  · intro p hp
    obtain ⟨hs,nt⟩ := mem_sdiff.mp hp
    obtain ⟨w,pass⟩ := mem_filter.mp hs
    obtain ⟨range,pa,r,q,hr,hq,e,b⟩ := mem_filter.mp w
    have nc : ¬(p+2).Prime := fun h => nt (mem_filter.mpr ⟨range,pa,h⟩)
    rcases hr with h|h
    · rw [h,one_mul] at e
      exact (nc (e ▸ hq)).elim
    have rq : r < q := (Nat.pow_lt_pow_iff_left (show v ≠ 0 by omega)).mp
      (b.trans_lt (Nat.pow_lt_pow_right hq.one_lt sep))
    have hi : p+2 ≤ x+2 := Nat.add_le_add_right (mem_Icc.mp range).2 _
    have bound : r ≤ M := (root_ge (by omega : 0 < u+v)
      ((smaller e b).trans (Nat.pow_le_pow_left hi u))).trans size
    change p+2 ∈ products A (x+2) M
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,r,q,h.one_lt,rq,hq,e,bound,?_⟩
    apply period_dvd
    intro i
    apply lower_mod h hq
    rw [e]
    rcases pass _ (listed i) with div|test
    · rcases (Nat.dvd_prime (A.prime i)).mp div with one|same
      · omega
      exact (nc (same.symm ▸ A.prime i)).elim
    exact test
  · intro i _ j _ h
    exact Nat.add_right_cancel h

theorem arbitrary {u v x M D : ℕ} (sep : u < v) (size : FactorRange.root u v x ≤ M)
    {bs : List ℕ} (listed : tests A bs) (cap : x+2 ≤ (D+1)^k) (L : ℕ) :
    L*(survivors u v x bs \ twins x).card ≤ L*(2^L)^2 + (A.bits*D+2)*M :=
  (Nat.mul_le_mul_left _ (partner A sep size listed)).trans (cover A cap L M)

#print axioms one_grid
#print axioms cover
#print axioms partner
#print axioms arbitrary
end
end PrimeWindows.Benchmark.Grid
