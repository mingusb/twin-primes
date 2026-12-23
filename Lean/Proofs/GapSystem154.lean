module
public import GapAllRows
public import GapOriginalLedger

@[expose] public section


/-! Connect the reciprocal sum, error tables, sieve forecasts and
obligatory events to the single-square criterion. Each input applies
only on the window on which its hypotheses hold. -/
namespace PrimeWindows.Gap.Progression.Pool
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark SingleBase
noncomputable section

open Bare
variable {H : Finset ℕ} {x : ℕ}

def square (z : Trial H) (n : ℕ) := z.ρ n * z.y n^2

/-- Any number of routes for parts of the same square can be
combined. Signed parts are allowed. -/
structure Portion (s : Finset ℕ) where
  f : ℕ → ℝ
  bound : Bill (charge s f)

namespace Portion
variable {s : Finset ℕ}

def zero (s : Finset ℕ) : Portion s :=
  ⟨fun _ => 0,0,by simp [charge]⟩

def sum (a b : Portion s) : Portion s :=
  ⟨fun n => a.f n+b.f n, a.bound.value+b.bound.value,by
    simp only [charge,add_mul,sum_add_distrib]
    exact add_le_add a.bound.valid b.bound.valid⟩

def all (l : List (Portion s)) := l.foldr sum (zero s)

def fromCounts {N : ℕ} {t : Screen} (base : Table x) (feeds : Feeds x) (n : ℕ)
    (f : ℕ → ℝ) (sub : s ⊆ band x) (top : 2*x+156 ≤ N)
    (skip : Pom.skipsThree t) (small : Bounds ((near 155 x).card:ℝ)) (p : Rates)
    {E : ℝ} (err : ((bandErrors t x N).card:ℝ) ≤ E)
    (ts : List Screen) (more : List (Bill (charge s f))) : Portion s :=
  ⟨f,offer (Table.repeatSweep feeds n base) f feeds.lower sub top skip small p err ts more⟩

end Portion

/-- This is the price that must be compared with the pair budget.
Apply every lower claim and upper estimate to the same event before
subtracting the guaranteed payments. -/
def estimate (z : Trial H) (sub : z.s ⊆ band x) (large : 3 ≤ x)
    (ps : List (Portion z.s)) (a : Allowance x (Icc 156 1000000))
    (cs : List (Claim x 1000000)) (ts : List Screen)
    (ok : covers z.s (fun n => square z n - (Portion.all ps).f n) a cs ts) :
    Bill (paid z) :=
  ⟨(Portion.all ps).bound.value + room a cs,by
    rw [paid_charge]
    exact (split (by decide) sub (Portion.all ps).f large (Portion.all ps).bound
      (f := square z) ok).valid⟩

def Accept (x : ℕ) (z : Trial H) (u : ℝ) : Prop :=
  ∃ (_sub : z.s ⊆ band x) (_large : 3 ≤ x) (ps : List (Portion z.s))
    (a : Allowance x (Icc 156 1000000)) (cs : List (Claim x 1000000))
    (ts : List Screen),
    covers z.s (fun n => square z n - (Portion.all ps).f n) a cs ts ∧
    (Portion.all ps).bound.value + room a cs ≤ u

theorem paid_le {z : Trial H} {u : ℝ} (ok : Accept x z u) :
    z.s ⊆ band x ∧ paid z ≤ u := by
  obtain ⟨sub,large,ps,a,cs,ts,o,hit⟩ := ok
  exact ⟨sub,(estimate z sub large ps a cs ts o).valid.trans hit⟩

theorem full154 (src : LocalScores) (fit : Fit H)
    (supply : ∀ k, ∃ x ≥ k, Necessary x →
      (∃ v : Table x, 0 < v.twins.lo) ∨
      ∃ (z : Trial H) (u : ℝ), Price.Forces z u ∧ Accept x z u) : RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := together src no
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨k,notClose⟩ : ∃ k, ¬Close k := by
    by_contra! yes
    exact no yes
  obtain ⟨x,late,s⟩ := supply (a+b+k)
  rcases s (ha x (by omega)) with ⟨v,low⟩|⟨z,u,f,h⟩
  · exact notClose (v.direct low (by omega))
  obtain ⟨sub,p⟩ := paid_le h
  have l : ∀ n ∈ z.s, b < n := fun n hn =>
    lt_of_le_of_lt (by omega : b ≤ x) (inside.mp (sub hn)).1
  exact (f (fun n hn => two_or_less fit (l n hn) hb)).not_ge
    ((restrict_mass z fit hb l).trans p)

#print axioms Portion.fromCounts
#print axioms estimate
#print axioms paid_le
#print axioms full154

end
end PrimeWindows.Gap.Progression.Pool
