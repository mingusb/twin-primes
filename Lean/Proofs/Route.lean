module
public import JointNetwork

@[expose] public section


/-! Feed the same interval to the counts, the reciprocal sum, and the
weighted gap test. The output can serve as the next input. -/
namespace PrimeWindows.Benchmark
open Filter ShiftTest
noncomputable section

/-- Proof of coverage at a specified cutoff, including the asymptotic error. -/
structure Applies (p : Policy) (δ ε : ℝ) (x : ℕ) : Prop where
  top : primeCount x ≤ (p.a+ε)*forecast x
  left : p.b*forecast x ≤ chenCount x
  right : p.candidates δ*forecast x ≤ restricted x

theorem applies (p : Policy) {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) :
    ∀ᶠ x in atTop, Applies p δ ε x := by
  filter_upwards [p.ceiling ε e,p.full,p.usable d] with x a b c
  exact ⟨a,b,c⟩

def inject {p : Policy} {δ ε : ℝ} {x : ℕ} (h : Applies p δ ε x) (s : Populations x) :
    Populations x :=
  { s with
    twins := s.twins.merge ⟨s.twins.lo,_,s.twins.lower,h.top⟩
    total := s.total.merge ⟨_,s.total.hi,h.left,s.total.upper⟩
    small := s.small.merge ⟨_,s.small.hi,h.right,s.small.upper⟩ }

structure Coverage (p : Policy) (δ ε : ℝ) (x : ℕ) : Prop where
  lo : Applies p δ ε x
  hi : Applies p δ ε (2*x)
  band : p.Ready δ ε x

theorem covers (p : Policy) {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) :
    ∀ᶠ x in atTop, Coverage p δ ε x := by
  obtain ⟨n,h⟩ := eventually_atTop.mp (applies p d e)
  filter_upwards [eventually_ge_atTop n,p.ready d e] with x hx rh
  exact ⟨h x hx,h (2*x) (by omega),rh⟩

structure Table (x : ℕ) where
  early : Populations x
  late : Populations (2*x)
  twins : Window x
  brun : Bounds Brun.brun
  partialB : Bounds (Brun.partialSum (x+2))
  tail : Bounds (rest (2*x+2))
  nearby : Bounds ((near 156 x).card:ℝ)
  missed : Bounds ((misses 156 x).card:ℝ)

namespace Table
variable {x : ℕ}

def mass (s : Table x) : Bounds (massGain x) :=
  let after := prefixFromTail s.brun s.tail
  after.difference s.partialB (by unfold massGain; ring)

def link (s : Table x) (extra : List (Window x)) : Table x :=
  let p := s.early.update
  let q := s.late.update
  let cnt := fromCounts p.twins q.twins
  let tw := s.twins.includeAll
    (cnt :: toCount s.mass :: fromNearby (by decide) s.nearby s.missed :: extra)
  let eq := reconcile p.twins tw q.twins
  let gap := s.missed.balance tw s.nearby (split_near (by decide) x)
  let late := toLater s.partialB tw
  let v := tw.merge eq.2.1
  { early := { p with twins := eq.1 }
    late := { q with twins := eq.2.2 }
    twins := v.merge gap.2.1
    brun := s.brun.merge (toBrun s.partialB tw s.tail)
    partialB := s.partialB.merge ((prefixFromTail s.brun s.tail).difference (toMass tw)
      (by unfold massGain; ring))
    tail := s.tail.merge (residual s.brun late)
    nearby := gap.2.2
    missed := gap.1 }

def pass {p : Policy} {δ ε : ℝ} (h : Coverage p δ ε x) (s : Table x)
    {j : ℕ} (hj : 0 < j) (size : 2*x+2 ≤ (2^j)^21)
    (r : Bounds (eliminated (2*x) [2,3]:ℝ))
    (hx : 3 ≤ x) (ms : List SieveKit.Method) (extra : List (Window x)) : Table x :=
  let a := inject h.lo s.early
  let b := Gap.partnerInput hj size (inject h.hi s.late) [2,3] (by simp) (by simp) r
  let w := Policy.addWindow h.band b.composites b.few s.twins
  let collected := Gap.collect a b s.mass hx (floorOf w) ms extra
  link { s with early := a, late := b } [w,collected]

def cost (s : Table x) {A : Finset ℕ} (b : ℕ → ℝ) (sub : A ⊆ band x)
    (cut : ℝ) (pos : 0 ≤ cut) : Gap.Bill (Gap.charge A b) :=
  Gap.countBill b sub cut pos s.nearby s.twins

theorem link_counts (s : Table x) (more : List (Window x)) :
    (s.link more).twins.Refines s.twins := by
  have a := s.twins.tighter
    (fromCounts s.early.update.twins s.late.update.twins :: toCount s.mass ::
      fromNearby (by decide) s.nearby s.missed :: more)
  exact ⟨a.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
    (min_le_left _ _).trans ((min_le_left _ _).trans a.2)⟩

theorem link_brun (s : Table x) (more : List (Window x)) :
    (s.link more).brun.Refines s.brun :=
  ⟨le_max_left _ _,min_le_left _ _⟩

theorem link_cost (s : Table x) (more : List (Window x)) {A : Finset ℕ}
    (b : ℕ → ℝ) (sub : A ⊆ band x) (cut : ℝ) (pos : 0 ≤ cut) :
    ((s.link more).cost b sub cut pos).value ≤ (s.cost b sub cut pos).value :=
  Gap.tightening (a':=(s.link more).nearby) (a:=s.nearby) (s:=A) (b:=b)
    pos ⟨le_max_left _ _,min_le_left _ _⟩ (s.link_counts more)

theorem direct {k : ℕ} (s : Table x) (h : 0 < s.twins.lo) (late : k ≤ x) :
    Gap.Close k := Gap.twin_direct s.twins h late

#print axioms covers
#print axioms pass
#print axioms link_counts
#print axioms link_brun
#print axioms link_cost
end Table
end
end PrimeWindows.Benchmark
