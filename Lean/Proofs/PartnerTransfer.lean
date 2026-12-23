module
public import PopulationExchange
public import FixedThreshold

@[expose] public section


/-! Combine the small-factor condition of Li and Liu with the
fixed-base counting argument. The objects counted are prime starts p
whose partner p+2 passes all tests but is composite. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange ShiftTest.Facts ShiftTest.Facts.Fixed Classical
noncomputable section
variable {k : ℕ}

def mistakes34 (x : ℕ) (bs : List ℕ) := survivors 3 4 x bs \ twins x

theorem partner_balance (x : ℕ) (bs : List ℕ) :
    ((survivors 3 4 x bs).card:ℝ) = ((mistakes34 x bs).card:ℝ) + primeCount x :=
  mass (genuine ..)

/-- A screen may include additional tests and may use a different order. -/
def tests (A : Basis k) (bs : List ℕ) := ∀ i, A.b i ∈ bs

theorem period_of_error {p x : ℕ} {bs : List ℕ} {A : Basis k}
    (listed : tests A bs) (bad : p ∈ mistakes34 x bs) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ r*q = p+2 ∧ p+2 ≤ x+2 ∧
      r^7 ≤ (x+2)^3 ∧ period A q ∣ r-1 := by
  obtain ⟨hs,notTwins⟩ := mem_sdiff.mp bad
  obtain ⟨hp,pass⟩ := mem_filter.mp hs
  obtain ⟨w,a,r,q,hr,hq,e,b⟩ := mem_filter.mp hp
  have nc : ¬(p+2).Prime := fun h => notTwins (mem_filter.mpr ⟨w,a,h⟩)
  rcases hr with eq|hr
  · rw [eq,one_mul] at e
    exact (nc (e ▸ hq)).elim
  have low : r^4 < q^4 := b.trans_lt (Nat.pow_lt_pow_right hq.one_lt (by decide))
  have rq : r < q := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp low
  have high : p+2 ≤ x+2 := Nat.add_le_add_right (mem_Icc.mp w).2 _
  refine ⟨r,q,hr,hq,rq,e,high,(smaller e b).trans (Nat.pow_le_pow_left high 3),?_⟩
  apply period_dvd
  intro i
  apply lower_mod hr hq
  rw [e]
  rcases pass _ (listed i) with div | test
  · rcases (Nat.dvd_prime (A.prime i)).mp div with one|same
    · omega
    exact (nc (same.symm ▸ A.prime i)).elim
  exact test

/-- Split the larger factor q at D^(k+1). A cap on the smaller factor
r is retained on the first part. The second part uses the product cap. -/
theorem separate {x M : ℕ} {bs : List ℕ} (A : Basis k) (listed : tests A bs)
    (L D : ℕ) (cap : (x+2)^3 ≤ M^7) :
    (mistakes34 x bs).card ≤
      (2^L)^2 + (box A L M D).card + (far A L (x+2) D).card := by
  let a := Icc 1 ((2^L)^2)
  have cover : (mistakes34 x bs).image (fun p => p+2) ⊆
      a ∪ box A L M D ∪ far A L (x+2) D := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨r,q,hr,hq,lt,e,size,small,dv⟩ := period_of_error listed hp
    have bound : r ≤ M := (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp (small.trans cap)
    rcases lt_or_ge q (2^L) with lo|hi
    · refine mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨by omega,?_⟩))
      rw [← e,sq]
      exact Nat.mul_le_mul (lt.trans lo).le lo.le
    rcases le_or_gt q (D^(k+1)) with mid|high
    · rw [← e]
      exact mem_union_left _ (mem_union_right _ (box_mem A hq hi mid hr.one_lt bound dv))
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,size⟩,r,q,hr.one_lt,high,hi,hq,e,dv⟩)
  have injective : Function.Injective (fun p : ℕ => p+2) := fun _ _ h => Nat.add_right_cancel h
  have h := (card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rwa [card_image_of_injective _ injective,show a.card = (2^L)^2 by
    unfold a; rw [Nat.card_Icc,Nat.add_sub_cancel]] at h

#print axioms period_of_error
#print axioms separate
end
end PrimeWindows.Benchmark
