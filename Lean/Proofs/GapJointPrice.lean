module
public import GapClaims
public import GapTransfer64

@[expose] public section


/-! Optimize several portions of a single charge at once. The first
portion may use count and screen information. The second is priced
together with all obligations, paying for every overlap. -/
namespace PrimeWindows.Gap.Progression.Pool
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark SingleBase
noncomputable section

variable {x D : ℕ} {s : Finset ℕ}

def room (a : Allowance x (Icc 156 D)) (cs : List (Claim x D)) :=
  a.limit - (Claim.stack cs).floor

def covers (s : Finset ℕ) (f : ℕ → ℝ) (a : Allowance x (Icc 156 D))
    (cs : List (Claim x D)) (ts : List Screen) : Prop :=
  ∀ n ∈ band x, ∀ d ∈ Icc 156 D, allowed ts n → allowed ts (n+d) →
    payout s f (n,d) + (Claim.stack cs).due (n,d) ≤ a.price (n,d)

theorem rooms {a : Allowance x (Icc 156 D)} (high : 156 ≤ D)
    (sub : s ⊆ band x) {f : ℕ → ℝ} {cs : List (Claim x D)} {ts : List Screen}
    (large : 3 ≤ x) (cover : covers s f a cs ts) :
    charge s f ≤ room a cs := by
  have h := Multi.cover (fun z => payout s f z + (Claim.stack cs).due z) a ts large cover
  rw [sum_add_distrib,payout_sum high sub] at h
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (Claim.stack cs).sound).trans h)

/-- The price can come from an arbitrary number of certified screen
estimates. Their pointwise weights need not have a common sign. -/
def offer {t : Screen} {N : ℕ} (v : Table x) (f : ℕ → ℝ)
    (large : 3 ≤ x) (sub : s ⊆ band x) (top : 2*x+156 ≤ N) (skip : Pom.skipsThree t)
    (small : Bounds ((near 155 x).card:ℝ)) (p : Rates)
    {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E)
    (ts : List Screen) (more : List (Bill (charge s f))) : Bill (charge s f) :=
  let late : ∀ n ∈ s, 3 < n := fun _ hn => large.trans_lt (inside.mp (sub hn)).1
  (v.price156 f large sub top skip small p err).best
    (v.cost f sub p.count p.pc :: screenBill f ts late :: more)

def split {a : Allowance x (Icc 156 D)} (high : 156 ≤ D)
    (sub : s ⊆ band x) {f : ℕ → ℝ} (g : ℕ → ℝ) {cs : List (Claim x D)} {ts : List Screen}
    (large : 3 ≤ x) (one : Bill (charge s g))
    (two : covers s (fun n => f n - g n) a cs ts) : Bill (charge s f) :=
  ⟨one.value + room a cs,by
    have h := rooms high sub large two
    simp only [charge,sub_mul,sum_sub_distrib] at h
    exact le_add_of_sub_left_le (by
      change charge s f - one.value ≤ room a cs
      exact (sub_le_sub le_rfl one.valid).trans h)⟩

def onlyCount (v : Table x) (bound : Bounds ((near D x).card:ℝ)) (high : 156 ≤ D)
    (c : ℝ) (nn : 0 ≤ c) : Allowance x (Icc 156 D) :=
  Multi.byStarts (fun _ h => lt_of_lt_of_le (by decide : 2 < 156) (mem_Icc.mp h).1)
    (fun _ h => (mem_Icc.mp h).2) (by omega) v bound nn

/-- The actual reduction when one extra label is outside the
exemptions. For the same allowance it is exactly its reserved price. -/
theorem added (a : Allowance x (Icc 156 D)) (cs : List (Claim x D)) (b : Claim x D) :
    room a (b::cs) = room a cs - b.floor := by
  change a.limit - (b.floor + (Claim.stack cs).floor) = a.limit - (Claim.stack cs).floor - b.floor
  ring

#print axioms rooms
#print axioms offer
#print axioms split
#print axioms added

end
end PrimeWindows.Gap.Progression.Pool
