module
public import CountForms
public import PublishedGap
public import GapFrequentRows

@[expose] public section


/-! Compare like with like. Ju uses arbitrary prime pairs. Ahmad requires two
successive gaps. The rate in the frequency claim is an additional conclusion.
The cited results are arguments of the theorems, never declarations of axioms. -/
namespace PrimeWindows.Gap.Differences
open Finset Extract Progression Smooth Classical
noncomputable section

def Bounded (E : ℕ → Prop) (r D : ℕ) := ∃ d ≤ D, Regular r d ∧ E d

def Rows (E : ℕ → Prop) :=
  5555 ≤ Tally E 0 1000000 ∧
  (∀ a : ℕ, 0 < a → ∃ j ∈ Icc 1 54, E (a*(6*j))) ∧
  Bounded E 31 2880 ∧ Bounded E 37 1320 ∧ Bounded E 41 1080 ∧
  Bounded E 43 456 ∧ Bounded E 47 336

theorem transfer_one {E : ℕ → Prop} {r D : ℕ} {H : Finset ℕ}
    (shape : Shape r D H) (h : Meets E H) : Bounded E r D := by
  obtain ⟨i,hi,j,hj,l,t⟩ := h
  have m := condition shape hi hj l
  exact ⟨_,m.1,m.2,t⟩

/-- Exactly five finite tuples suffice for these five conclusions. -/
theorem five
    (h31 : TwoIn set31) (h37 : TwoIn set37) (h41 : TwoIn tight41)
    (h43 : TwoIn set43) (h47 : TwoIn set47) :
    Bounded Pair 31 2880 ∧ Bounded Pair 37 1320 ∧ Bounded Pair 41 1080 ∧
    Bounded Pair 43 456 ∧ Bounded Pair 47 336 :=
  ⟨transfer_one marks31 (difference_of_twice h31),
    transfer_one marks37 (difference_of_twice h37),
    transfer_one better41 (difference_of_twice h41),
    transfer_one marks43 (difference_of_twice h43),
    transfer_one marks47 (difference_of_twice h47)⟩

theorem all {E : ℕ → Prop} (src : Captures E) : Rows E := by
  have given {r D : ℕ} {H : Finset ℕ} (h : Shape r D H) : Bounded E r D :=
    transfer_one h (src H h.size h.misses)
  exact ⟨(many_multiples src 1000000).1,fun _ p => cover_six src p, given marks31,
    given marks37, given better41, given marks43, given marks47⟩

theorem arbitrary (src : DHL 34) : Rows Pair := all (ordinary_capture src)
theorem consecutive (src : Counts.Linear 34) : Rows After := all (Counts.fixed src)
theorem after_long (src : Published.printed) : Rows After :=
  all (after_capture (Published.local_scores src))
theorem frequency (src : Flanks.Universal) : Rows Flanks.Follows :=
  all (Flanks.capture src)

#print axioms five
#print axioms arbitrary
#print axioms consecutive
#print axioms after_long
#print axioms frequency
end
end PrimeWindows.Gap.Differences
