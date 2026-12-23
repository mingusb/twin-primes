module
public import GapCounts
public import GapDisjoint
public import GapWheel

@[expose] public section


/-! Combine the gap, prime-test, almost-prime, twin-count and reciprocal
sum routes. Each contribution is a proof for the indicated weights
and range, so no unweighted count is silently used as a weight. -/
namespace PrimeWindows.Gap
open Finset SieveKit ShiftTransfer Classical PrimeWindows.Benchmark
noncomputable section

/-- Feed a bound on rejected candidates and the two-base false-positive
bound into cumulative counts, then into the upper price of a long gap. -/
def partnerInput {x j : ℕ} (hj : 0 < j) (cap : x+2 ≤ (2^j)^21)
    (p : Populations x) (bs : List ℕ) (two : 2 ∈ bs) (three : 3 ∈ bs)
    (r : Bounds (eliminated x bs:ℝ)) : Populations x :=
  let u := p.update
  let l := u.small.lo-r.hi-26*(2^j:ℝ)^13/(4*j)
  let cert : Bounds (primeCount x) :=
    ⟨l,u.twins.hi,PrimeWindows.Benchmark.combine hj cap two three r.upper u.small.lower,
      u.twins.upper⟩
  { u with twins := u.twins.merge cert }

/-- Results for the global Brun sum need the tails at both ends. -/
def brunInput {x : ℕ} (total : Bounds Brun.brun)
    (early : Bounds (rest (x+2))) (late : Bounds (rest (2*x+2))) : Window x :=
  fromSums (prefixFromTail total early) (prefixFromTail total late)

structure Bill (q : ℝ) where
  value : ℝ
  valid : q ≤ value

def Bill.choose {q : ℝ} (a b : Bill q) : Bill q :=
  ⟨min a.value b.value,le_min a.valid b.valid⟩

def Bill.best {q : ℝ} (a : Bill q) (more : List (Bill q)) := more.foldl Bill.choose a

theorem Bill.nonincrease {q : ℝ} (a : Bill q) (more : List (Bill q)) :
    (a.best more).value ≤ a.value := by
  induction more generalizing a with
  | nil => exact le_rfl
  | cons b bs ih => exact (ih (a.choose b)).trans (min_le_left _ _)

theorem Bill.stack {q : ℝ} (a : Bill q) (old more : List (Bill q)) :
    (a.best (old++more)).value ≤ (a.best old).value := by
  unfold best
  rw [List.foldl_append]
  exact nonincrease _ _

def screenBill {s : Finset ℕ} (b : ℕ → ℝ) (rs : List Screen)
    (large : ∀ n ∈ s, 3 < n) : Bill (charge s b) :=
  ⟨endpointCap s b rs,screen_upper rs large⟩

def isolatedBill {s : Finset ℕ} {N : ℕ} (b : ℕ → ℝ) (t : Screen)
    (extent : ∀ n ∈ s, 3 < n ∧ n+156 ≤ N)
    (cut : ℝ) (pos : 0 ≤ cut) (e : Bounds ((errs t N).card:ℝ)) : Bill (charge s b) :=
  ⟨isolatedCost s b t cut + cut*e.hi,isolation t extent pos e.upper⟩

def countBill {x : ℕ} {s : Finset ℕ} (b : ℕ → ℝ) (sub : s ⊆ ShiftTest.band x)
    (cut : ℝ) (pos : 0 ≤ cut) (a : Bounds ((near 156 x).card:ℝ))
    (t : Window x) : Bill (charge s b) :=
  ⟨excess s b cut + cut*(a.hi-t.lo),cap_by_count b sub cut pos a t⟩

def netBill {s : Finset ℕ} {b w : ℕ → ℝ} (charges : Bill (charge s b))
    (credits : Bill (-credit s w)) : Bill (charge s b-credit s w) :=
  ⟨charges.value+credits.value,by rw [sub_eq_add_neg]; exact add_le_add charges.valid credits.valid⟩

def screenCredit {s : Finset ℕ} {w : ℕ → ℝ} (rs : List Screen)
    (large : ∀ n ∈ s, 3 < n) (pos : ∀ n ∈ s, 0 ≤ w n) : Bill (-credit s w) :=
  ⟨-emptyFloor s w rs,neg_le_neg (screen_lower rs large pos)⟩

theorem use_network {k : ℕ} {s : Finset ℕ} {w t b : ℕ → ℝ}
    (above : ∀ n ∈ s, k < n) (large : ∀ n ∈ s, 3 < n)
    (pos : ∀ n ∈ s, 0 ≤ w n) (minor : ∀ n ∈ s, t n ≤ w n)
    (price : ∀ n ∈ s, 2*t n-w n ≤ b n) (rs : List Screen)
    (charges : List (Bill (charge s b))) (credits : List (Bill (-credit s w)))
    (joint : List (Bill (charge s b-credit s w)))
    (gain : ((netBill ((screenBill b rs large).best charges)
      ((screenCredit rs large pos).best credits)).best joint).value <
      score s t - ∑ n ∈ s, w n) : Close k := by
  let bill := (netBill ((screenBill b rs large).best charges)
    ((screenCredit rs large pos).best credits)).best joint
  apply signed_gain above pos minor price
  have g := bill.valid.trans_lt gain
  linarith only [g]

#print axioms partnerInput
#print axioms Bill.stack
#print axioms use_network
end
end PrimeWindows.Gap
