import GapCover

/-! A certificate for all positive even x. The offsets on the small
side of each row are fixed. No search procedure is trusted. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem extends1 : Extends [(3,1),(5,4),(7,1),(11,9),(13,7)] := by
  apply extension_check _ ([0,4,6,10,12,16,24,30,34,40,46,52,54,60,66,72,76,82,84,90,94,100,102,112,114,124,126,132,136,142,144,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends2 : Extends [(3,1),(5,3),(7,2),(11,3),(13,1)] := by
  apply extension_check _ ([0,4,6,10,18,24,28,34,40,46,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,126,130,136,138,144,148,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends3 : Extends [(3,0),(5,2),(7,6),(11,5),(13,1)] := by
  apply extension_check _ ([0,2,8,14,18,24,30,32,42,44,50,54,68,72,74,78,80,84,92,98,102,108,110,114,120,122,128,134,138,140,144,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends4 : Extends [(3,0),(5,0),(7,4),(11,5),(13,3)] := by
  apply extension_check _ ([0,2,6,8,12,20,26,30,36,42,48,50,56,62,68,72,78,80,86,90,96,98,108,110,120,122,128,132,138,140,146,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends5 : Extends [(3,2),(5,1),(7,3),(11,6),(13,12)] := by
  apply extension_check _ ([0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,110,116,122,126,132,140,144,146,150,152] : List ℕ).toFinset 152
  all_goals decide +kernel

theorem extends6 : Extends [(3,0),(5,4),(7,1),(11,4),(13,10)] := by
  apply extension_check _ ([0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,110,116,122,126,132,140,144,146,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends7 : Extends [(3,1),(5,4),(7,5),(11,3),(13,7)] := by
  apply extension_check _ ([0,4,6,10,16,22,24,30,34,42,46,52,60,64,66,72,76,84,90,94,100,106,112,114,120,126,130,132,136,142,144,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends8 : Extends [(3,0),(5,2),(7,6),(11,4),(13,12)] := by
  apply extension_check _ ([0,2,8,12,14,18,24,30,32,38,42,44,50,54,60,68,72,74,78,80,84,98,102,108,110,120,122,128,134,138,144,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends9 : Extends [(3,2),(5,2),(7,6),(11,7),(13,5)] := by
  apply extension_check _ ([0,2,6,8,12,20,26,30,36,42,48,50,56,62,68,72,78,80,86,90,96,98,108,110,120,122,128,132,138,140,146,150,152] : List ℕ).toFinset 152
  all_goals decide +kernel

theorem extends10 : Extends [(3,1),(5,4),(7,6),(11,6),(13,10),(17,8)] := by
  apply extension_check _ ([0,4,10,12,16,22,24,30,36,40,42,46,52,54,64,66,70,82,84,96,100,102,106,114,120,124,126,130,136,142,144,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends11 : Extends [(3,2),(5,1),(7,5),(11,9),(13,9),(17,12)] := by
  apply extension_check _ ([0,2,6,12,14,20,26,30,32,36,42,50,54,56,60,72,74,86,90,92,102,104,110,114,116,120,126,132,134,140,144,146,152] : List ℕ).toFinset 152
  all_goals decide +kernel

theorem extends12 : Extends [(3,1),(5,3),(7,2),(11,8),(13,1),(17,12)] := by
  apply extension_check _ ([0,4,6,10,18,24,28,34,36,40,46,48,54,60,66,70,76,78,84,88,94,106,108,120,124,126,130,136,138,144,148,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends13 : Extends [(3,0),(5,4),(7,3),(11,7),(13,7),(17,10)] := by
  apply extension_check _ ([0,2,6,12,14,20,26,30,32,36,42,50,54,56,60,72,74,86,90,92,102,104,110,114,116,120,126,132,134,140,144,146,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends14 : Extends [(3,0),(5,0),(7,2),(11,2),(13,6),(17,4)] := by
  apply extension_check _ ([0,6,8,12,18,20,26,32,36,38,42,48,50,60,62,66,78,80,92,96,98,102,110,116,120,122,126,132,138,140,146,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends15 : Extends [(3,1),(5,3),(7,5),(11,3),(13,1),(17,4)] := by
  apply extension_check _ ([0,4,6,10,16,18,24,28,30,34,46,48,60,66,70,76,78,84,88,94,100,106,108,114,118,120,126,130,136,144,148,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends16 : Extends [(3,0),(5,0),(7,1),(11,10),(13,3),(17,14)] := by
  apply extension_check _ ([0,2,6,12,18,20,26,30,38,42,48,56,60,62,68,72,80,86,90,96,102,108,110,116,122,126,128,132,138,140,146,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem extends17 : Extends [(3,2),(5,2),(7,4),(11,4),(13,8),(17,6)] := by
  apply extension_check _ ([0,6,8,12,18,20,26,32,36,38,42,48,50,60,62,66,78,80,92,96,98,102,110,116,120,122,126,132,138,140,146,150,152] : List ℕ).toFinset 152
  all_goals decide +kernel

def guards : List Exceptions := [
  [(3,1),(5,4),(7,1),(11,9),(13,7)],
  [(3,1),(5,3),(7,2),(11,3),(13,1)],
  [(3,0),(5,2),(7,6),(11,5),(13,1)],
  [(3,0),(5,0),(7,4),(11,5),(13,3)],
  [(3,2),(5,1),(7,3),(11,6),(13,12)],
  [(3,0),(5,4),(7,1),(11,4),(13,10)],
  [(3,1),(5,4),(7,5),(11,3),(13,7)],
  [(3,0),(5,2),(7,6),(11,4),(13,12)],
  [(3,2),(5,2),(7,6),(11,7),(13,5)],
  [(3,1),(5,4),(7,6),(11,6),(13,10),(17,8)],
  [(3,2),(5,1),(7,5),(11,9),(13,9),(17,12)],
  [(3,1),(5,3),(7,2),(11,8),(13,1),(17,12)],
  [(3,0),(5,4),(7,3),(11,7),(13,7),(17,10)],
  [(3,0),(5,0),(7,2),(11,2),(13,6),(17,4)],
  [(3,1),(5,3),(7,5),(11,3),(13,1),(17,4)],
  [(3,0),(5,0),(7,1),(11,10),(13,3),(17,14)],
  [(3,2),(5,2),(7,4),(11,4),(13,8),(17,6)]]

theorem extensions : ∀ E ∈ guards, Extends E := by
  intro E m
  simp only [guards,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact extends1
  · exact extends2
  · exact extends3
  · exact extends4
  · exact extends5
  · exact extends6
  · exact extends7
  · exact extends8
  · exact extends9
  · exact extends10
  · exact extends11
  · exact extends12
  · exact extends13
  · exact extends14
  · exact extends15
  · exact extends16
  · exact extends17

set_option maxHeartbeats 24000000 in
theorem guard_check : impossible 8 guards = true := by decide +kernel

theorem every_block (src : LocalScores) (no : ¬RecursWithin 154)
    {x : ℕ} (pos : 0 < x) (even : x%2 = 0) :
    ∃ g ∈ spectrum (x+154), x ≤ g :=
  cover_forces extensions guard_check src no pos even

#print axioms every_block


end
end PrimeWindows.Gap.Progression
