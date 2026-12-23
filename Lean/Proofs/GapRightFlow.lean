module
public import GapMatched

@[expose] public section


/-! Insert both sides of the block count into the existing table
and price a single class on the same interval. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

open PrimeWindows.Gap.Progression.Right Pool
variable {x : ℕ} {p : Policy} {δ ε : ℝ}

structure Measured (p : Policy) (δ ε : ℝ) (x : ℕ) : Prop extends Joined p δ ε x where
  blocks : Both x 1000000

theorem measured (src : LocalScores) (no : ¬RecursWithin 154)
    (p : Policy) (d : 0 < δ) (e : 0 < ε) :
    ∃ k, ∀ x ≥ k, Measured p δ ε x := by
  obtain ⟨a,u⟩ := together_all src no p d e
  obtain ⟨b,w⟩ := both_counts src no 1000000
  exact ⟨a+b,fun x hx => ⟨u x (by omega),w x (by omega)⟩⟩

def Measured.rightCap (r : Measured p δ ε x)
    (s : Bounds ((primes x).card:ℝ)) : Bounds ((near 1000000 x).card:ℝ) :=
  ⟨0,s.hi-591387840,Nat.cast_nonneg _, by
    apply le_sub_iff_add_le.mpr
    exact le_trans (by exact_mod_cast r.blocks.2) s.upper⟩

theorem Measured.flow (r : Measured p δ ε x) (v : Table x) (a : FiniteFeeds x) (f : Feeds x)
    (s : Bounds ((primes x).card:ℝ)) (t : Bounds ((near 1000000 x).card:ℝ)) :
    let earlier := chain r.toLinked v a (some f) s t
    let w := combine earlier highMark r.blocks.1 (t.merge (r.rightCap s))
    let y := w.sweep (r.toJoined.withRates f)
    y.Retains v ∧ y.nearby.hi ≤ min (t.hi-591387840) (s.hi-1182775680) := by
  intro earlier w y
  have old := (chain_bound r.toLinked v a (some f) s t).1
  obtain ⟨b,u⟩ := feeds earlier highMark r.blocks.1 (t.merge (r.rightCap s))
  have j := Table.sweep_tighter w (r.toJoined.withRates f)
  refine ⟨(j.comp b).comp old,j.2.1.2.trans (u.trans ?_)⟩
  change min t.hi (s.hi-591387840) - (↑(591387840:ℕ):ℝ) ≤ _
  rw [show ((591387840:ℕ):ℝ) = 591387840 by norm_num]
  exact le_min (by linarith only [min_le_left t.hi (s.hi-591387840)])
    (by linarith only [min_le_right t.hi (s.hi-591387840)])

def room156 (T P V : ℝ) := min (T-591463115) (P-1182850955) - V

theorem Measured.one_cost (r : Measured p δ ε x)
    {s : Finset ℕ} (sub : s ⊆ band x) {a : ℕ}
    (modulo : ∀ n ∈ s, n%14640915779490 = a) {B : ℝ} {f : ℕ → ℝ} (nn : 0 ≤ B)
    (cap : ∀ n ∈ s, f n ≤ B) (large : 3 ≤ x) (v : Table x)
    (u : Bounds ((primes x).card:ℝ)) (t : Bounds ((near 1000000 x).card:ℝ)) :
    charge s f ≤ B * room156 t.hi u.hi v.twins.lo := by
  have h := residual (by decide) highMark sub modulo nn cap r.blocks.1 r.allClasses
    large v (t.merge (r.rightCap u))
  norm_num at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ nn)
  change min t.hi (u.hi-591387840) - v.twins.lo - 591463115 ≤ _
  unfold room156
  rw [le_sub_iff_add_le]
  exact le_min (by linarith only [min_le_left t.hi (u.hi-591387840)])
    (by linarith only [min_le_right t.hi (u.hi-591387840)])

theorem improvement (T P V : ℝ) :
    room156 T P V + 591137885 ≤ min (T-325230) (P-330785) - V := by
  unfold room156
  rw [le_sub_iff_add_le]
  exact le_min (by linarith only [min_le_left (T-591463115) (P-1182850955)])
    (by linarith only [min_le_right (T-591463115) (P-1182850955)])

theorem final154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    (p : Policy) (d : 0 < δ) (e : 0 < ε)
    (supply : ∀ k, ∃ x ≥ k, Measured p δ ε x →
      (∃ v : Table x, 0 < v.twins.lo) ∨
      ∃ (s : Bare.Trial H) (u : ℝ), Renewal.Supports s u ∧ Accept x s u) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := measured src no p d e
  apply no
  apply chain154 src fit
  intro k
  obtain ⟨x,l,t⟩ := supply (a+k)
  exact ⟨x,by omega,fun _ => t (ha x (by omega))⟩

#print axioms Measured.flow
#print axioms Measured.one_cost
#print axioms improvement
#print axioms final154

end
end PrimeWindows.Gap.Progression.Bands
