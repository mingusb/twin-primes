import ColumnSieve

/-! A runnable interface for upper bounds in whole numbers of partners. -/
namespace SieveExchange
open ShiftTest ShiftTest.Facts ShiftTest.Facts.Sieve Finset SieveKit

structure Cost where
  amount : ℕ → ℕ → ℕ
  valid : ∀ X, 3 ≤ X → ∀ q, q.Prime → (column X q).card ≤ amount X q

def install (a : Cost) (R : ℕ → ℕ → Prop) [∀ X, DecidablePred (R X)]
    (f : ℕ → ℕ → ℕ)
    (h : ∀ X, 3 ≤ X → ∀ q, q.Prime → R X q → (column X q).card ≤ f X q) :
    Cost where
  amount X q := if R X q then min (a.amount X q) (f X q) else a.amount X q
  valid X hx q hq := by
    split
    · exact le_min (a.valid X hx q hq) (h X hx q hq ‹_›)
    · exact a.valid X hx q hq

def combine (a b : Cost) :=
  install a (fun _ _ => True) b.amount (fun X hx q hq _ => b.valid X hx q hq)

def oddSlots : Cost where
  amount X q := X/(2*q)+1
  valid _ hx _ hq := by
    have h := (card_le_card (locate hx hq)).trans card_image_le
    rwa [card_range] at h

/-- Both screens must retain genuine pairs. Neither needs to recognize primes. -/
def counted (left right : List Screen) : Cost where
  amount X q := ((Icc q ((2*X+2)/q)).filter fun r =>
    X+2 < q*r ∧ left.all (fun t => t.keep (q*r-2)) ∧
      (r ≤ 3 ∨ right.all (fun t => t.keep r))).card
  valid X hx q _ := by
    apply card_le_card
    intro r hr
    obtain ⟨bound,prime,le,p,win,pr,e⟩ := mem_filter.mp hr
    have lo := (inside.mp win).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le,Nat.le_of_lt_succ (mem_range.mp bound)⟩,
      by omega, ?_, ?_⟩
    · rw [e,Nat.add_sub_cancel]
      exact List.all_eq_true.mpr fun t _ => t.safe p (by omega) pr
    · exact or_iff_not_imp_left.mpr fun h =>
        List.all_eq_true.mpr fun t _ => t.safe r (by omega) prime

def factors (X y : ℕ) := (Icc 1 (2*X+2).sqrt).filter fun q => q.Prime ∧ y < q
def cost (a : Cost) (X y : ℕ) := ∑ q ∈ factors X y, a.amount X q
def size (X y : ℕ) := ((TwinPipeline.pool X).filter fun p => y < (p+2).minFac).card

theorem size_eq (X y : ℕ) : size X y = poolSize X y := by
  rw [size, TwinPipeline.pool_eq, poolSize, eligiblePool]
  congr 1
  classical
  ext p
  simp only [mem_filter]
  rfl

theorem cost_le (a b : Cost) (X y : ℕ) :
    cost (combine a b) X y ≤ min (cost a X y) (cost b X y) := by
  apply le_min <;> apply sum_le_sum <;> intro q _ <;> simp [combine,install]

def applyCost (a : Cost) {X : ℕ} (hx : 3 ≤ X) (y : ℕ) (hy : y ≤ X+2) : Floor X :=
  ⟨size X y - cost a X y, by
    have c : (composites X y).card ≤ cost a X y := by
      apply (cover X y).trans
      exact sum_le_sum fun q h => a.valid X hx q (mem_filter.mp h).2.1
    rw [size_eq,pool_balance hy]
    omega⟩

theorem stronger (a b : Cost) {X : ℕ} (hx : 3 ≤ X) (y : ℕ) (hy : y ≤ X+2) :
    max (applyCost a hx y hy).value (applyCost b hx y hy).value ≤
      (applyCost (combine a b) hx y hy).value := by
  have h := cost_le a b X y
  simp only [applyCost]
  omega

def plug (a : Cost) (y : ℕ) : Method :=
  restricted (fun X => y ≤ X+2) (fun _ hx hy => applyCost a hx y hy)

noncomputable def analytic (a : Cost) {X : ℕ} (hx : 3 ≤ X) (y : ℕ) :
    ColumnSieve.Bound X y where
  upper q := a.amount X q
  valid q h := by exact_mod_cast a.valid X hx q (mem_filter.mp h).2.1

/-- Two independent residue screens. Both check the predecessor and cofactor. -/
def residues (d : ℕ) :=
  let tests := [divisor 2, divisor d]
  counted tests tests

def demo (a : Cost) := applyCost a (X := 28) (by decide) 1 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem example_counts :
    size 28 1 = 6 ∧ cost (residues 3) 28 1 = 6 ∧ cost (residues 5) 28 1 = 7 ∧
      cost (combine (residues 3) (residues 5)) 28 1 = 5 := by decide +kernel

theorem joint_success :
    (demo (residues 3)).value = 0 ∧ (demo (residues 5)).value = 0 ∧
    (demo (combine (residues 3) (residues 5))).value = 1 ∧
    ∃ p : ℕ, 28 < p ∧ p ≤ 56 ∧ p.Prime ∧ (p+2).Prime := by
  obtain ⟨s,a,b,c⟩ := example_counts
  have h : (demo (combine (residues 3) (residues 5))).value = 1 := by
    simp [demo,applyCost,s,c]
  refine ⟨?_,?_,h,reports _ (zero_lt_one.trans_eq h.symm)⟩ <;>
    simp [demo,applyCost,s,a,b]

#print axioms joint_success
#print axioms stronger
#print axioms applyCost
#print axioms analytic
end SieveExchange
