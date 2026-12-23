module
public import GapSmoothBill

@[expose] public section


/-! End-to-end transfer for a fixed number of copies. A sufficiently
small price for whichever ceiling wins yields the desired recurrence. -/
namespace PrimeWindows.Gap.Flanks
open Guard Finset Classical Bare Progression Bands Benchmark ShiftTransfer ShiftTest SieveKit
noncomputable section
variable {H : Finset ℕ} {z : Trial H} {Z R M x a K q r : ℕ} {p : Policy} {δ ε : ℝ}

def finalSlots (T P V : ℝ) (K x R q r Z M : ℕ) :=
  min (ceiling T P V K x R (cost34 (room x) Z M)) (wheelFee x q r Z M)

theorem slot_limit (w : WheelCap H Z q r)
    (meas : Measured p δ ε x) (h : Right.Multiplicity x 1000000 K)
    (fit : Fit H) (sub : z.s ⊆ band x) (modulo : ∀ n ∈ z.s, n%qstep = a)
    (hz : 1 < Z) (cut : Z^280 ≤ M) (large : 3 ≤ x)
    (v : Table x) (u : Bounds ((primes x).card:ℝ))
    (t : Bounds ((near 1000000 x).card:ℝ)) (wide : 156 ≤ R) :
    ((starts z Z R).card:ℝ) ≤ finalSlots t.hi u.hi v.twins.lo K x R q r Z M := by
  have sub' : starts z Z R ⊆ z.s := filter_subset _ _
  have k (n) (hn : n ∈ starts z Z R) := (mem_filter.mp hn).2.2
  have m := meas.copies h (sub'.trans sub) (fun n hn => modulo n (sub' hn))
    (B:=1) (f:=fun _ => 1) zero_le_one (fun _ _ => le_rfl) large v u t
  rw [same _ k,one_mul] at m
  have b := mark_cap fit (sub'.trans sub) (fun n hn => modulo n (sub' hn)) hz cut
    (fun _ hn => (mem_filter.mp hn).2.1)
  have count := multiple_periods w fit (sub'.trans sub) (fun n hn => modulo n (sub' hn))
    hz cut (fun _ hn => (mem_filter.mp hn).2.1)
  exact le_min (le_min m (le_min (by exact_mod_cast capacity (sub'.trans sub) k wide) b)) count

structure Budget (x K : ℕ) (z : Trial H) (Z R : ℕ) extends Witness z Z R where
  q : ℕ
  r : ℕ
  a : ℕ
  sieve : WheelCap H Z q r
  inside : z.s ⊆ band x
  modulo : ∀ n ∈ z.s, n%qstep = a
  depth : 1 < Z
  cut : Z^280 ≤ M
  large : 3 ≤ x
  table : Table x
  top : Bounds ((primes x).card:ℝ)
  nearTop : Bounds ((near 1000000 x).card:ℝ)
  wide : 156 ≤ R
  enough : U * finalSlots nearTop.hi top.hi table.twins.lo K x R q r Z M ≤ smoothBudget

theorem solve_budget (src : LocalScores) (fit : Fit H) (p : Policy)
    (d : 0 < δ) (e : 0 < ε) (K : ℕ)
    (supply : ∀ k, ∃ x ≥ k, Measured p δ ε x → Right.Multiplicity x 1000000 K →
      ∃ (z : Trial H) (Z R : ℕ), Nonempty (Budget x K z Z R)) : RecursWithin 154 := by
  apply solve_copies src fit p d e K
  intro k
  obtain ⟨x,l,h⟩ := supply k
  refine ⟨x,l,fun m c => ?_⟩
  obtain ⟨z,Z,R,⟨w⟩⟩ := h m c
  exact ⟨z,Z,R,⟨w.toWitness⟩,w.inside,w.toWitness.from_count
    (slot_limit w.sieve m c fit w.inside w.modulo w.depth w.cut w.large
      w.table w.top w.nearTop w.wide) w.enough⟩

#print axioms slot_limit
#print axioms solve_budget
end
end PrimeWindows.Gap.Flanks
