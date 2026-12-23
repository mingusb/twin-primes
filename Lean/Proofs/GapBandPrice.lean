module
public import GapCostTransfer
public import GapLowTransfer

@[expose] public section


/-! All reserves and score options on a common interval. No transfer
of an observed finite price to an asymptotic assertion is made here. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

open Pool Smooth
variable {x : ℕ}

structure Joint (x : ℕ) : Prop where
  prior : Pool.Necessary x
  factors : Ternary (found x 1000000)
  endCount : 249955 ≤ (longer 1 x 1000000).card
  primorial : 1836 ≤ ((starts 1 x).image (fun n => n%200560490130)).card
  allClasses : 75276 ≤ ((starts 1 x).image (fun n => n%14640915779490)).card

theorem joint (src : LocalScores) (no : ¬RecursWithin 154) :
    ∃ k, ∀ x ≥ k, Joint x := by
  obtain ⟨a,ha⟩ := Pool.together src no
  obtain ⟨b,hb⟩ := triangle_in_band src no
  obtain ⟨c,hc⟩ := long_floor src no (by decide : 0 < 1)
  obtain ⟨d,hd⟩ := JointCRT.fixed31 src no (by decide : 0 < 1)
  obtain ⟨e,he⟩ := full src no (by decide : 0 < 1)
  exact ⟨a+b+c+d+e,fun x h => ⟨ha x (by omega),hb x (by omega),hc x (by omega),
    hd x (by omega),he x (by omega)⟩⟩

theorem highMark : 156 ≤ 1000000 := by decide

def merge (h : Joint x) (v : Table x) (a : FiniteFeeds x) (c : Option (Feeds x))
    (top : Bounds ((near 1000000 x).card:ℝ)) : Table x :=
  (combine v highMark h.endCount top).integrate a c

theorem updated (h : Joint x) (v : Table x) (a : FiniteFeeds x) (c : Option (Feeds x))
    (top : Bounds ((near 1000000 x).card:ℝ)) :
    (merge h v a c top).Retains v ∧ (merge h v a c top).nearby.hi ≤ top.hi-249955 := by
  have f := feeds v highMark h.endCount top
  have t := Table.integrated (combine v highMark h.endCount top) a c
  exact ⟨t.comp f.1,t.2.1.2.trans (by exact_mod_cast f.2)⟩

theorem one_old_class (h : Joint x) {s : Finset ℕ} (sub : s ⊆ band x) {a : ℕ}
    (modulo : ∀ n ∈ s, n%200560490130 = a) {M : ℝ} {f : ℕ → ℝ} (nn : 0 ≤ M)
    (cap : ∀ n ∈ s, f n ≤ M) (large : 3 ≤ x) (v : Table x)
    (top : Bounds ((near 1000000 x).card:ℝ)) :
    charge s f + 235670*M ≤ M * (top.hi - v.twins.lo - 16120) := by
  have t := residual (by decide) highMark sub modulo nn cap h.endCount h.primorial large v top
  norm_num at t
  linarith only [t]

theorem one_full_class (h : Joint x) {s : Finset ℕ} (sub : s ⊆ band x) {a : ℕ}
    (modulo : ∀ n ∈ s, n%14640915779490 = a) {M : ℝ} {f : ℕ → ℝ} (nn : 0 ≤ M)
    (cap : ∀ n ∈ s, f n ≤ M) (large : 3 ≤ x) (v : Table x)
    (top : Bounds ((near 1000000 x).card:ℝ)) :
    charge s f ≤ M * (top.hi - v.twins.lo - 325230) := by
  have t := residual (by decide) highMark sub modulo nn cap h.endCount h.allClasses large v top
  norm_num at t
  exact t

theorem direct154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    (supply : ∀ k, ∃ x ≥ k, Joint x →
      (∃ v : Table x, 0 < v.twins.lo) ∨
      ∃ (s : Bare.Trial H) (u : ℝ), Renewal.Supports s u ∧ Accept x s u) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := joint src no
  apply no
  apply Pool.full154 src fit
  intro k
  obtain ⟨x,l,q⟩ := supply (a+k)
  refine ⟨x,by omega,fun _ => ?_⟩
  rcases q (ha x (by omega)) with v | ⟨s,u,f,h⟩
  · exact .inl v
  exact .inr ⟨s,u,Renewal.transfer f,h⟩

#print axioms joint
#print axioms updated
#print axioms one_old_class
#print axioms one_full_class
#print axioms direct154

end
end PrimeWindows.Gap.Progression.Bands
