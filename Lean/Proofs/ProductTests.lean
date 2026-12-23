module
public import GapRelay
public import PartnerQuarter
public import PartnerDense

@[expose] public section


/-! Each test list partitions the very same set of composite partners.
Retain its own rejects and passing mistakes together. Combine only the
resulting totals, then send the best bounds back to every test list. -/
namespace PrimeWindows.Benchmark
open Finset ShiftTest ShiftTransfer SieveKit
noncomputable section

structure Report (x : ℕ) where
  bases : List ℕ
  rejects : Bounds (eliminated x bases:ℝ)
  errors : Bounds ((mistakes34 x bases).card:ℝ)

namespace Report
variable {x : ℕ}

theorem partition (x : ℕ) (bs : List ℕ) :
    splitProducts x = (eliminated x bs:ℝ) + (mistakes34 x bs).card := by
  linarith only [accounting x bs, split_mass x]

def total (s : Report x) : Bounds (splitProducts x) :=
  s.rejects.sum s.errors (partition x _)

def feed (m : Bounds (splitProducts x)) (s : Report x) : Report x :=
  let r := s.rejects.balance s.errors m (partition x _)
  ⟨s.bases,r.1,r.2.1⟩

theorem returned (m : Bounds (splitProducts x)) (s : Report x) :
    (feed m s).rejects.Refines s.rejects ∧ (feed m s).errors.Refines s.errors := by
  simp only [feed,Bounds.Refines,Bounds.balance,Bounds.merge]
  exact ⟨⟨le_max_left _ _,min_le_left _ _⟩,⟨le_max_left _ _,min_le_left _ _⟩⟩

def quarter {bs : List ℕ} {j : ℕ} (hj : 15 ≤ j)
    (cap : x+2 ≤ (2^j)^21) (two : 2 ∈ bs) (three : 3 ∈ bs)
    (r : Bounds (eliminated x bs:ℝ)) : Report x :=
  ⟨bs,r,0,5*(2^j:ℝ)^13/(16*j),by positivity,Rectangle.quarter_bound hj two three cap⟩

def many {bs : List ℕ} {j : ℕ} (jp : 0 < j) (cap : x+2 ≤ 2^(7*j))
    (full : (ShiftTest.Facts.Products.Sparse.first (7*j)).toFinset ⊆ bs.toFinset)
    (r : Bounds (eliminated x bs:ℝ)) : Report x :=
  ⟨bs,r,0,((7*Grid.width (7*j)+3)*2^(3*j):ℕ),by positivity,
    Nat.cast_le.mpr (Grid.dense jp cap full)⟩

def combine (p : Populations x) (rs : List (Report x)) : Populations x :=
  { p with few := p.few.includeAll (rs.map total) } |>.update

theorem improves (p : Populations x) (rs : List (Report x)) :
    (combine p rs).few.Refines p.few := by
  let q := { p with few := p.few.includeAll (rs.map total) }
  have a := q.tighter
  have b := Bounds.tighter p.few (rs.map total)
  exact ⟨b.1.trans a.2.2.2.2.1,a.2.2.2.2.2.trans b.2⟩

end Report

def Table.reports {x : ℕ} (v : Table x)
    (l : List (Report x)) (r : List (Report (2*x))) (extra : List (Window x)) : Table x :=
  let a := Report.combine v.early l
  let b := Report.combine v.late r
  link {v with early := a,late := b} extra

#print axioms Report.partition
#print axioms Report.returned
#print axioms Report.improves
#print axioms Table.reports
end
end PrimeWindows.Benchmark
