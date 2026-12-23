module
public import GapFortyOne
public import SieveSavings

@[expose] public section


/-! Add a pattern without deleting its predecessor. The new count
bounds, with any other compatible bounds, apply on the same intervals
as the short-gap tests. No threshold is inferred for small x. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

open Filter Pool Smooth SieveDigits
variable {x : ℕ} {δ ε : ℝ}

structure Joined (p : Policy) (δ ε : ℝ) (x : ℕ) : Prop extends Linked x where
  short41 : Required tight41 x 1000000
  rates : Coverage p δ ε x

theorem together_all (src : LocalScores) (no : ¬RecursWithin 154)
    (p : Policy) (d : 0 < δ) (e : 0 < ε) :
    ∃ k, ∀ x ≥ k, Joined p δ ε x := by
  obtain ⟨a,ha⟩ := linked src no
  obtain ⟨b,hb⟩ := must_meet src no better41 (by decide : 1080 ≤ 1000000)
  obtain ⟨c,hc⟩ := eventually_atTop.mp (covers p d e)
  exact ⟨a+b+c,fun x h => ⟨ha x (by omega),hb x (by omega),hc x (by omega)⟩⟩

def Joined.bill {p : Policy} (a : Joined p δ ε x)
    (l : List (Claim x 1000000)) (b : ℝ) (nn : 0 ≤ b) : Claim x 1000000 :=
  Claim.stack (Claim.pattern a.short41 b nn :: l)

theorem bill_total {p : Policy} (a : Joined p δ ε x)
    (l : List (Claim x 1000000)) (b : ℝ) (nn : 0 ≤ b) :
    (a.bill l b nn).floor = b + (Claim.stack l).floor := rfl

def Joined.withRates {p : Policy} (a : Joined p δ ε x) (f : Feeds x) : Feeds x :=
  {f with first := p, more := [], δ := δ, ε := ε, used := a.rates}

theorem Joined.propagate {p : Policy} (j : Joined p δ ε x)
    (v : Table x) (a : FiniteFeeds x) (f : Feeds x)
    (s : Bounds ((primes x).card:ℝ)) (t : Bounds ((near 1000000 x).card:ℝ)) :
    let old := chain j.toLinked v a (some f) s t
    let y := old.sweep (j.withRates f)
    y.Retains v ∧ y.nearby.hi ≤ min (t.hi-249955) (s.hi-255510) := by
  obtain ⟨r,h⟩ := chain_bound j.toLinked v a (some f) s t
  have u := Table.sweep_tighter (chain j.toLinked v a (some f) s t) (j.withRates f)
  exact ⟨u.comp r,u.2.1.2.trans h⟩

theorem adjusted154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    (c : Cited) (q : CountLimit (price area)) (ps : List Policy)
    (d : 0 < δ) (e : 0 < ε)
    (supply : ∀ k, ∃ x ≥ k, Joined ((adjusted c q).addAll ps) δ ε x →
      (∃ v : Table x, 0 < v.twins.lo) ∨
      ∃ (s : Bare.Trial H) (u : ℝ), Renewal.Supports s u ∧ Accept x s u) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := together_all src no ((adjusted c q).addAll ps) d e
  apply no
  apply chain154 src fit
  intro k
  obtain ⟨x,l,t⟩ := supply (a+k)
  exact ⟨x,by omega,fun _ => t (ha x (by omega))⟩

#print axioms Joined.propagate
#print axioms adjusted154

end
end PrimeWindows.Gap.Progression.Bands
