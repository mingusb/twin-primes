import GapCascade

/-! Explicit tests for the recurring gap spectrum. The search is outside
the proof. Only the displayed sets of marks are needed for verification. -/
namespace PrimeWindows.Gap
open Finset

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem sixBy208Row5 : Witness 208 [158,160,168,178] := by
  refine ⟨([0,10,18,24,28,34,36,40,46,48,54,60,64,66,70,76,78,88,90,94,106,108,120,124,126,130,138,144,148,150,154,160,168,178] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row6 : Witness 208 [160,166,168,178] := by
  refine ⟨([0,10,12,18,24,28,30,34,40,48,52,54,58,70,72,84,88,90,100,102,108,112,114,118,124,130,132,138,142,144,150,154,160,178] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row10 : Witness 208 [160,164,168,170,174,180] := by
  refine ⟨([0,6,10,28,34,36,40,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,124,126,130,136,138,144,148,150,154,160,174,180] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row12 : Witness 208 [158,160,170,174,176,180,186] := by
  refine ⟨([0,6,10,28,34,36,40,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,124,126,130,136,138,144,148,150,154,160,180,186] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row14 : Witness 208 [162,164,166,168,172,186,190] := by
  refine ⟨([0,4,18,22,24,28,40,42,54,60,64,70,72,78,82,88,94,100,102,108,112,114,120,124,130,138,142,144,148,150,154,168,172,190] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row15 : Witness 208 [158,164,170,176,182,188,194,200] := by
  refine ⟨([0,6,18,24,48,50,54,56,60,66,68,74,78,80,84,90,96,98,104,110,116,120,126,134,138,144,146,150,158,164,176,188,194,200] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row16 : Witness 208 [166,168,180,184,190,196,198,204,208] := by
  refine ⟨([0,54,58,60,64,66,70,78,84,88,94,96,100,106,114,120,124,126,130,136,138,144,148,150,154,166,168,180,184,190,196,198,204,208] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row17 : Witness 208 [166,168,170,172,174,184,186,190,192,208] := by
  refine ⟨([0,16,18,36,40,54,58,60,64,66,70,84,88,94,96,100,106,108,114,120,124,126,130,136,138,144,148,150,166,168,184,186,190,208] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row18 : Witness 208 [158,160,164,166,170,174,180,182,186,192,198] := by
  refine ⟨([0,6,16,28,34,40,48,54,58,60,66,70,76,84,88,94,96,100,108,114,118,124,126,130,136,138,144,150,154,160,166,180,186,198] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row19 : Witness 208 [162,164,170,174,176,182,186,188,192,194,200,204] := by
  refine ⟨([0,4,10,18,22,28,30,40,42,52,54,60,64,70,72,78,82,88,94,100,102,108,114,120,124,130,138,142,144,148,150,154,192,204] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row20 : Witness 208 [176,180,182,184,186,190,192,194,196,198,200,204,208] := by
  refine ⟨([0,4,54,58,60,66,70,78,84,88,94,96,100,106,108,114,120,124,126,130,136,138,144,148,150,154,180,184,186,190,196,198,204,208] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row21 : Witness 208 [172,174,178,180,182,186,188,190,192,194,196,198,200,204,208] := by
  refine ⟨([0,4,10,16,18,54,58,60,66,70,78,84,88,94,96,100,106,108,114,120,124,126,130,136,138,144,148,150,154,190,196,198,204,208] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem sixBy208Row22 : Witness 208 [166,172,174,178,180,184,186,188,190,192,194,196,198,200,204,208] := by
  refine ⟨([0,4,10,12,18,24,54,58,60,64,70,72,78,82,84,88,94,100,102,108,112,114,120,124,130,138,142,148,150,154,190,198,204,208] : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

def sixBy208Rows : List (List ℕ) := [
  [156],
  [158,162],
  [160,162],
  [158,164,168,174],
  [158,160,168,178],
  [160,166,168,178],
  [162,170,174,176,180],
  [160,166,172,178,184],
  [164,168,170,172,174,178],
  [160,164,168,170,174,180],
  [162,164,166,168,176,180],
  [158,160,170,174,176,180,186],
  [158,170,174,176,180,182,186],
  [162,164,166,168,172,186,190],
  [158,164,170,176,182,188,194,200],
  [166,168,180,184,190,196,198,204,208],
  [166,168,170,172,174,184,186,190,192,208],
  [158,160,164,166,170,174,180,182,186,192,198],
  [162,164,170,174,176,182,186,188,192,194,200,204],
  [176,180,182,184,186,190,192,194,196,198,200,204,208],
  [172,174,178,180,182,186,188,190,192,194,196,198,200,204,208],
  [166,172,174,178,180,184,186,188,190,192,194,196,198,200,204,208]]

theorem sixBy208Valid : ∀ r ∈ sixBy208Rows, Witness 208 r := by
  intro r h
  simp only [sixBy208Rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact widenWitness (by decide) fiveBy186Row1
  · exact widenWitness (by decide) fiveBy186Row2
  · exact widenWitness (by decide) fiveBy186Row3
  · exact widenWitness (by decide) fiveBy186Row4
  · exact sixBy208Row5
  · exact sixBy208Row6
  · exact widenWitness (by decide) fiveBy186Row5
  · exact widenWitness (by decide) fiveBy186Row6
  · exact widenWitness (by decide) fiveBy186Row7
  · exact sixBy208Row10
  · exact widenWitness (by decide) fiveBy186Row8
  · exact sixBy208Row12
  · exact widenWitness (by decide) fiveBy186Row11
  · exact sixBy208Row14
  · exact sixBy208Row15
  · exact sixBy208Row16
  · exact sixBy208Row17
  · exact sixBy208Row18
  · exact sixBy208Row19
  · exact sixBy208Row20
  · exact sixBy208Row21
  · exact sixBy208Row22

set_option maxHeartbeats 12000000 in
theorem sixBy208Check : rulesOut 5 sixBy208Rows = true := by decide +kernel

theorem sixBy208 (h : DHL 34) : RecursWithin 154 ∨ 5 < (spectrum 208).card :=
  spectrum_test (by decide) sixBy208Valid sixBy208Check h

#print axioms sixBy208
end PrimeWindows.Gap
