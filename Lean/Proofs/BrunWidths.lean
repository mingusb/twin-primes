module
public import BrunRoom

@[expose] public section


namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19
set_option maxHeartbeats 34000000

/-- Inspect the lengths, not the packed prime counts, except at
the four one-block exceptions to the uniform 32-bit test. -/
theorem room_first : Room dFull0 := by
  repeat' first | apply joined | (apply high <;> decide) | (apply single <;> decide)

theorem room_second : Room dFull1 := by
  repeat' first | apply joined | (apply high <;> decide) | (apply single <;> decide)

#print axioms room_first
#print axioms room_second

end
end PrimeWindows.Brun.Repair
