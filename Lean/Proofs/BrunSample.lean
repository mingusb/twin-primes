module
public import DirectLedger

@[expose] public section


namespace PrimeWindows.Brun.Sample
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000


theorem subset_location {s : Finset ℕ} {a b : ℕ} (sub : s ⊆ centers a b)
    (ha : 402 ≤ a) : Enclosed s a b (radial lanes s.card) := by
  apply combined (fun x m => interval a b x (sub m))
  intro h hh
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hh
  exact bound (s:=s) (fun x m => valid_wheel ha x (sub m)) (certified k)





end
end PrimeWindows.Brun.Sample
