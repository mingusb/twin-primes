module
public import ColumnSieve

@[expose] public section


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


def applyCost (a : Cost) {X : ℕ} (hx : 3 ≤ X) (y : ℕ) (hy : y ≤ X+2) : Floor X :=
  ⟨size X y - cost a X y, by
    have c : (composites X y).card ≤ cost a X y := by
      apply (cover X y).trans
      exact sum_le_sum fun q h => a.valid X hx q (mem_filter.mp h).2.1
    rw [size_eq,pool_balance hy]
    omega⟩




/-- Two independent residue screens. Both check the predecessor and cofactor. -/
def residues (d : ℕ) :=
  let tests := [divisor 2, divisor d]
  counted tests tests


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem example_counts :
    size 28 1 = 6 ∧ cost (residues 3) 28 1 = 6 ∧ cost (residues 5) 28 1 = 7 ∧
      cost (combine (residues 3) (residues 5)) 28 1 = 5 := by decide +kernel


#print axioms applyCost
end SieveExchange
