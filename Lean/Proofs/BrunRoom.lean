module
public import BrunRadius

@[expose] public section


namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def Room : Book → Prop
  | .run _ w ns => w ≤ 2500000000000 ∧ ∀ n ∈ ns, 160*n ≤ w
  | .join s t => Room s ∧ Room t

theorem joined {u v : Book} (x : Room u) (y : Room v) : Room (u.join v) :=
  And.intro x y

theorem high {a w k b : ℕ} (h : w ≤ 2500000000000)
    (l : 160*4294967296 ≤ w) : Room (.run a w (counts k b)) := by
  refine ⟨h,?_⟩
  intro n m
  suffices n < 4294967296 by omega
  clear h l
  induction k generalizing b with
  | zero => simp [counts] at m
  | succ k ih =>
    rw [counts,List.mem_cons] at m
    rcases m with rfl|v
    · exact Nat.mod_lt _ (by decide)
    exact ih v

theorem single {a w n : ℕ} (h : w ≤ 2500000000000)
    (l : 160*n ≤ w) : Room (.run a w [n]) :=
  ⟨h,fun _ m => by rwa [List.mem_singleton.mp m]⟩

#print axioms high

end
end PrimeWindows.Brun.Repair
