import GapSpectrum

/-! Explicit tests for the recurring gap spectrum. The search is outside
the proof. Only the displayed sets of marks are needed for verification. -/
namespace PrimeWindows.Gap
open Finset

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem fiveBy186Row1 : Witness 186 [156] := by
  refine ⟨([0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row2 : Witness 186 [158,162] := by
  refine ⟨([0,8,14,18,24,30,32,42,44,50,54,68,72,74,78,80,84,92,98,102,108,110,114,120,122,128,134,138,140,144,150,152,158,162] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row3 : Witness 186 [160,162] := by
  refine ⟨([0,2,8,12,14,18,24,30,32,38,42,44,50,54,60,68,72,74,78,80,84,98,102,108,110,120,122,128,134,138,144,150,152,162] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row4 : Witness 186 [158,164,168,174] := by
  refine ⟨([0,20,24,30,32,38,42,44,48,54,60,62,68,72,74,80,84,90,98,102,104,108,110,114,128,132,138,140,150,152,158,164,168,174] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row5 : Witness 186 [162,170,174,176,180] := by
  refine ⟨([0,4,6,10,18,28,34,36,40,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,124,126,130,136,138,144,148,150,154,180] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row6 : Witness 186 [160,166,172,178,184] := by
  refine ⟨([0,6,12,24,30,34,40,46,52,54,60,66,72,76,82,84,90,94,100,102,112,114,124,126,132,136,142,144,150,154,160,166,172,184] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row7 : Witness 186 [164,168,170,172,174,178] := by
  refine ⟨([0,4,6,10,24,28,34,36,40,46,48,54,60,66,70,76,78,84,88,94,106,108,120,124,126,130,136,138,144,148,150,154,174,178] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row8 : Witness 186 [162,164,166,168,176,180] := by
  refine ⟨([0,12,14,26,32,36,42,44,50,54,60,66,72,74,80,84,86,92,96,102,110,114,116,120,122,126,140,144,150,152,162,164,176,180] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row9 : Witness 186 [164,168,170,174,176,180] := by
  refine ⟨([0,4,6,10,28,34,36,40,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,124,126,130,136,138,144,148,150,154,174,180] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row10 : Witness 186 [158,168,176,180,182,186] := by
  refine ⟨([0,4,6,10,18,28,34,36,40,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,124,126,130,136,138,144,148,150,154,186] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem fiveBy186Row11 : Witness 186 [158,170,174,176,180,182,186] := by
  refine ⟨([0,6,32,36,38,42,48,50,56,60,62,66,68,78,80,90,92,98,102,108,110,116,120,126,132,138,146,150,152,158,176,180,182,186] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

def fiveBy186Rows : List (List ℕ) := [
  [156],
  [158,162],
  [160,162],
  [158,164,168,174],
  [162,170,174,176,180],
  [160,166,172,178,184],
  [164,168,170,172,174,178],
  [162,164,166,168,176,180],
  [164,168,170,174,176,180],
  [158,168,176,180,182,186],
  [158,170,174,176,180,182,186]]

theorem fiveBy186Valid : ∀ r ∈ fiveBy186Rows, Witness 186 r := by
  intro r h
  simp only [fiveBy186Rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fiveBy186Row1
  · exact fiveBy186Row2
  · exact fiveBy186Row3
  · exact fiveBy186Row4
  · exact fiveBy186Row5
  · exact fiveBy186Row6
  · exact fiveBy186Row7
  · exact fiveBy186Row8
  · exact fiveBy186Row9
  · exact fiveBy186Row10
  · exact fiveBy186Row11

set_option maxHeartbeats 12000000 in
theorem fiveBy186Check : rulesOut 4 fiveBy186Rows = true := by decide +kernel

theorem fiveBy186 (h : DHL 34) : RecursWithin 154 ∨ 4 < (spectrum 186).card :=
  spectrum_test (by decide) fiveBy186Valid fiveBy186Check h

#print axioms fiveBy186
end PrimeWindows.Gap
