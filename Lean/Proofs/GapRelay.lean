module
public import TableInputs
public import GapNoTwin
public import WideJoint

@[expose] public section


/-! Route all inputs through the same window and the same weights.
External sieve coefficients enter only through Coverage. -/
namespace PrimeWindows.Benchmark
open ShiftTest ShiftTransfer Finset SieveKit SingleBase
noncomputable section

def fiveInput {x j : ℕ} (hj : 15 ≤ j) (cap : x+2 ≤ (2^j)^21)
    (p : Populations x) (r : Bounds (eliminated x [2,3]:ℝ)) : Populations x :=
  let u := p.update
  let l := u.small.lo-r.hi-5*(2^j:ℝ)^13/(4*j)
  let cert : Bounds (primeCount x) :=
    ⟨l,u.twins.hi,combine_five hj cap (bs:=[2,3]) (by simp) (by simp)
      r.upper u.small.lower,u.twins.upper⟩
  { u with twins := u.twins.merge cert }

namespace Table
variable {x : ℕ}

def strongPass {p : Policy} {δ ε : ℝ} (h : Coverage p δ ε x) (v : Table x)
    {j : ℕ} (hj : 15 ≤ j) (size : 2*x+2 ≤ (2^j)^21)
    (r : Bounds (eliminated (2*x) [2,3]:ℝ))
    (hx : 3 ≤ x) (ms : List Method) (extra : List (Window x))
    (earlyTail : Bounds (rest (x+2))) : Table x :=
  let a := inject h.lo v.early
  let b := fiveInput hj size (inject h.hi v.late) r
  let w := Policy.addWindow h.band b.composites b.few v.twins
  let found := Gap.collect a b v.mass hx (floorOf w) ms extra
  tails {v with early := a, late := b} earlyTail [w,found]

def fake (v : Table x) (t : Screen) : Bounds (falseMass x t) :=
  (Bounds.exactValue (recordedMass x t)).difference v.mass
    (by unfold falseMass massGain; ring)

def price156 {s : Finset ℕ} {N : ℕ} {t : Screen} (v : Table x) (w : ℕ → ℝ)
    (big : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    (short : Bounds ((near 155 x).card:ℝ)) (p : Gap.Rates)
    {E : ℝ} (err : ((Gap.bandErrors t x N).card:ℝ) ≤ E) :
    Gap.Bill (Gap.charge s w) :=
  Gap.reserveBill w big sub top skip v.twins (v.fake t) v.nearby short
    p.count p.free p.all p.pc p.pd p.pu err

end Table
end
end PrimeWindows.Benchmark

namespace PrimeWindows.Gap
open PrimeWindows.Benchmark Finset SieveKit ShiftTransfer ShiftTest SingleBase
noncomputable section

/-- Compute the stronger price if no close pair exists. Under that
assumption every recorded twin spends one error. Keep all independent
upper bounds and all certified credits as well. -/
def relay {x N : ℕ} {s : Finset ℕ} {t : Screen} (v : Table x) (w : ℕ → ℝ)
    (big : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    (short : Bounds ((near 155 x).card:ℝ)) (p : Rates)
    {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E)
    (pos : ∀ n ∈ s, 0 ≤ w n) (rs : List Screen)
    (other : List (Bill (charge s w))) (more : List (Bill (-credit s w))) : ℝ :=
  let late : ∀ n ∈ s, 3 < n := fun _ hn => big.trans_lt (inside.mp (sub hn)).1
  let price := (v.price156 w big sub top skip short p err).best
    (screenBill w rs late :: v.cost w sub p.count p.pc :: other)
  let rebate := (screenCredit rs late pos).best more
  min price.value (costIfEmpty x s t w v.nearby short p E) + rebate.value

theorem relay154 {x k N : ℕ} {s : Finset ℕ} {t : Screen} {w : ℕ → ℝ}
    (v : Table x) (large : k ≤ x) (big : 3 ≤ x) (sub : s ⊆ band x)
    (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    (short : Bounds ((near 155 x).card:ℝ)) (p : Rates)
    {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E)
    (obs : Supports k s w) (rs : List Screen)
    (other : List (Bill (charge s w))) (more : List (Bill (-credit s w)))
    (enough : 0 < v.twins.lo ∨
      relay v w big sub top skip short p err obs.2.1 rs other more ≤
        0.000006605 * ∑ n ∈ s, w n) : Close k := by
  rcases enough with direct|bound
  · exact v.direct direct large
  by_contra bad
  apply bad
  apply use_net obs
  apply le_trans _ bound
  rw [sub_eq_add_neg]
  exact add_le_add (le_min (Bill.valid _)
    (no_close_charge w large bad big sub top skip v.nearby short p err)) (Bill.valid _)

#print axioms Table.strongPass
#print axioms Table.fake
#print axioms Table.price156
#print axioms relay154
end
end PrimeWindows.Gap
