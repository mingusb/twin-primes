module
public import FactErrorBudget

@[expose] public section


/-! A certificate for a list of modular tests. Count distinct products of
the tested prime bases, with repetitions allowed, below the larger factor.
Each must give a different root of unity. This forces a large common divisor
of the two predecessors even if the list skips most of the small primes. -/
namespace ShiftTest.Facts.Products
open Finset
noncomputable section

def words (bs : List ℕ) (s : ℕ) :=
  (Icc 1 s).filter fun a => a.primeFactors ⊆ bs.toFinset

theorem words_mono {s t : ℕ} {bs cs : List ℕ} (size : s ≤ t)
    (more : bs.toFinset ⊆ cs.toFinset) : words bs s ⊆ words cs t := by
  intro a ha
  obtain ⟨h, sub⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl size h, sub.trans more⟩

theorem products_pass {q r : ℕ} {bs : List ℕ}
    (hq : 1 < q) (hr : r.Prime) (pass : passesList bs (q*r))
    {a : ℕ} (pos : 0 < a) (all : a.primeFactors ⊆ bs.toFinset) :
    a^(q*r-1) ≡ 1 [MOD q*r] := by
  induction a using Nat.recOnMul with
  | zero => omega
  | one => rw [one_pow]
  | prime p hp =>
    rw [hp.primeFactors, singleton_subset_iff, List.mem_toFinset] at all
    rcases pass p all with h|h
    · rcases hp.eq_one_or_self_of_dvd _ h with u|u
      · have := Nat.le_mul_of_pos_right q hr.pos
        omega
      · exact False.elim (Nat.not_prime_mul (ne_of_gt hq) hr.ne_one (u.symm ▸ hp))
    exact h
  | mul u v ihu ihv =>
    have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
    have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [h] at pos)
    rw [Nat.primeFactors_mul hu.ne' hv.ne', union_subset_iff] at all
    rw [mul_pow]
    simpa only [one_mul] using (ihu hu all.1).mul (ihv hv all.2)

theorem root {q r a : ℕ} (hq : 1 < q) (hr : r.Prime)
    (pass : a^(q*r-1) ≡ 1 [MOD q*r]) : (a : ZMod r)^(Nat.gcd (q-1) (r-1)) = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have h := lower_mod_factor hq hr pass
  have nz : (a : ZMod r) ≠ 0 := by
    intro e
    rw [e, zero_pow (Nat.sub_ne_zero_of_lt hq)] at h
    exact zero_ne_one h
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)))

theorem force_gcd_any {q r s : ℕ} {bs : List ℕ} (hq : 1 < q) (hr : r.Prime)
    (cap : s < r) (pass : passesList bs (q*r)) :
    (words bs s).card ≤ Nat.gcd (q-1) (r-1) := by
  let : Fact r.Prime := ⟨hr⟩
  let : DecidableEq (ZMod r) := Classical.decEq _
  let d := Nat.gcd (q-1) (r-1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hq)
  have small : ∀ a ∈ words bs s, a < r :=
    fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).2.trans_lt cap
  let f (a : ℕ) := (a : ZMod r)
  calc
    _ ≤ (Polynomial.nthRootsFinset d (1 : ZMod r)).card := by
      apply card_le_card_of_injOn f
      · intro a ha
        obtain ⟨lo, h⟩ := mem_filter.mp ha
        exact (Polynomial.mem_nthRootsFinset hd _).mpr
          (root hq hr (products_pass hq hr pass (mem_Icc.mp lo).1 h))
      · intro a ha b hb e
        have z : (a : ZMod r).val = (b : ZMod r).val := congrArg ZMod.val e
        rwa [ZMod.val_natCast_of_lt (small a ha), ZMod.val_natCast_of_lt (small b hb)] at z
    _ ≤ _ := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d _)

theorem force_gcd {q r s : ℕ} {bs : List ℕ} (hq : q.Prime) (hr : r.Prime)
    (cap : s < r) (pass : passesList bs (q*r)) :
    (words bs s).card ≤ Nat.gcd (q-1) (r-1) :=
  force_gcd_any hq.one_lt hr cap pass

/-- A lower bound that needs no enumeration of the products. -/
theorem choose_bound {bs : List ℕ} {ps : Finset ℕ} {b t s : ℕ}
    (prime : ∀ p ∈ ps, p.Prime) (sub : ps ⊆ bs.toFinset)
    (cap : ∀ p ∈ ps, p ≤ b) (small : b^t ≤ s) :
    ps.card.choose t ≤ (words bs s).card := by
  rw [← card_powersetCard]
  let f (a : Finset ℕ) := ∏ p ∈ a, p
  have factors : ∀ a ∈ powersetCard t ps, (f a).primeFactors = a := by
    intro a ha
    exact Nat.primeFactors_prod fun p hp => prime p ((mem_powersetCard.mp ha).1 hp)
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨part, sz⟩ := mem_powersetCard.mp ha
    have pos : 0 < f a := prod_pos fun p hp => (prime p (part hp)).pos
    have lo : f a ≤ b^t := by
      rw [← sz]
      exact prod_le_pow_card _ _ _ fun p hp => cap p (part hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,lo.trans small⟩, (factors a ha).symm ▸ part.trans sub⟩
  · intro a ha b hb e
    exact (factors a ha).symm.trans ((congrArg Nat.primeFactors e).trans (factors b hb))

#print axioms force_gcd
#print axioms choose_bound
end
end ShiftTest.Facts.Products
