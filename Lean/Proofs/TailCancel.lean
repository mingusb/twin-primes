module
public import Route

@[expose] public section


/-! The same uncertain value of Brun's constant occurs at both
endpoints. Subtract the tails before propagating any uncertainty. -/
namespace PrimeWindows.Benchmark
open Brun
noncomputable section

variable {x : ℕ} (b : Bounds brun)
  (l : Bounds (rest (x+2))) (r : Bounds (rest (2*x+2)))

def fromTails : Bounds (massGain x) :=
  l.difference r (by unfold rest massGain; ring)

def fromPrefixes : Bounds (massGain x) :=
  (prefixFromTail b r).difference (prefixFromTail b l) (by unfold massGain; ring)

theorem saved_width :
    (fromTails l r).lo = (fromPrefixes b l r).lo + (b.hi-b.lo) ∧
    (fromTails l r).hi = (fromPrefixes b l r).hi - (b.hi-b.lo) := by
  simp only [fromTails,fromPrefixes,prefixFromTail,Bounds.difference]
  constructor <;> ring

theorem cancel_better : (fromTails l r).Refines (fromPrefixes b l r) := by
  obtain ⟨h,g⟩ := saved_width b l r
  have w := sub_nonneg.mpr (b.lower.trans b.upper)
  constructor <;> linarith only [h,g,w]

theorem tighter_twins : (toCount (fromTails l r)).Refines (Gap.brunInput b l r) :=
  count_tightens (cancel_better b l r)

def Table.tails (s : Table x) (a : Bounds (rest (x+2))) (more : List (Window x)) :=
  let left := a.merge (residual s.brun s.partialB)
  let right := s.tail
  let w := toCount (fromTails left right)
  let e := s.partialB.merge (prefixFromTail s.brun left)
  let p := s.brun.merge (e.sum left (by unfold rest; ring))
  Table.link {s with partialB := e, brun := p} (w :: more)

#print axioms saved_width
#print axioms tighter_twins
#print axioms Table.tails
end
end PrimeWindows.Benchmark
