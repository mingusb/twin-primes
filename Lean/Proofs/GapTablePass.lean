module
public import ProductTests
public import QuarterCredit

@[expose] public section


/-! The same pass handles one or many factor tests at either endpoint.
Insert a policy only with proof of its applicability to this very window.
Keep the shorter list of rejected partners paired with its own errors. -/
namespace PrimeWindows.Benchmark
open ShiftTest ShiftTransfer Finset SieveKit
noncomputable section

structure Feeds (x : ℕ) where
  first : Policy
  more : List Policy
  δ : ℝ
  ε : ℝ
  used : Coverage (first.addAll more) δ ε x
  left : List (Report x)
  right : List (Report (2*x))
  methods : List Method
  others : List (Window x)
  earlier : Bounds (rest (x+2))
  lower : 3 ≤ x

namespace Table
variable {x : ℕ}

/-- Reconcile all five counts at both ends, take the tail difference,
then bring the resulting interval count back to the two endpoints. -/
def sweep (v : Table x) (f : Feeds x) : Table x :=
  let a := Report.combine (inject f.used.lo v.early) f.left
  let b := Report.combine (inject f.used.hi v.late) f.right
  let w := Policy.addWindow f.used.band b.composites b.few v.twins
  let counted := Gap.collect a b v.mass f.lower (floorOf w) f.methods f.others
  let joined := tails {v with early := a, late := b} f.earlier [w,counted]
  reports joined (f.left.map (Report.feed joined.early.few))
    (f.right.map (Report.feed joined.late.few)) [counted]

def repeatSweep (f : Feeds x) : ℕ → Table x → Table x
  | 0,v => v
  | n+1,v => (repeatSweep f n v).sweep f

def Retains (w v : Table x) :=
  w.twins.Refines v.twins ∧ w.nearby.Refines v.nearby ∧ w.brun.Refines v.brun

theorem retain_merge {a : ℝ} (b d : Bounds a) : (b.merge d).Refines b :=
  ⟨le_max_left _ _,min_le_left _ _⟩

theorem retain_link (s : Table x) (more : List (Window x)) :
    (s.link more).Retains s :=
  ⟨s.link_counts more, ⟨le_max_left _ _,min_le_left _ _⟩,s.link_brun more⟩

theorem Retains.comp {a b c : Table x} (h : a.Retains b) (k : b.Retains c) : a.Retains c :=
  ⟨⟨k.1.1.trans h.1.1,h.1.2.trans k.1.2⟩,
   ⟨k.2.1.1.trans h.2.1.1,h.2.1.2.trans k.2.1.2⟩,
   ⟨k.2.2.1.trans h.2.2.1,h.2.2.2.trans k.2.2.2⟩⟩

theorem retain_tails (s : Table x) (a : Bounds (rest (x+2))) (more : List (Window x)) :
    (s.tails a more).Retains s := by
  unfold tails
  dsimp only
  apply (retain_link _ _).comp
  exact ⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,retain_merge _ _⟩

theorem retain_reports (s : Table x) (l : List (Report x)) (r : List (Report (2*x)))
    (extra : List (Window x)) : (s.reports l r extra).Retains s := by
  unfold reports
  dsimp only
  exact retain_link _ _

theorem sweep_tighter (s : Table x) (f : Feeds x) : (s.sweep f).Retains s := by
  unfold sweep
  dsimp only
  apply (retain_reports _ _ _ _).comp
  exact retain_tails _ _ _

theorem repeat_tighter (v : Table x) (f : Feeds x) (n : ℕ) :
    (repeatSweep f n v).Retains v := by
  induction n with
  | zero => exact ⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  | succ n ih => exact (sweep_tighter _ f).comp ih

theorem repeat_cost (v : Table x) (f : Feeds x) (n : ℕ) {A : Finset ℕ}
    (b : ℕ → ℝ) (sub : A ⊆ band x) (cut : ℝ) (pos : 0 ≤ cut) :
    ((repeatSweep f n v).cost b sub cut pos).value ≤ (v.cost b sub cut pos).value :=
  Gap.tightening (s := A) (b := b) pos (repeat_tighter v f n).2.1 (repeat_tighter v f n).1

#print axioms sweep_tighter
#print axioms repeat_tighter
#print axioms repeat_cost
end Table

end
end PrimeWindows.Benchmark
