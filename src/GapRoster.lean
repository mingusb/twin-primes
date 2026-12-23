import GapTagSum

/-! Twenty patterns of span 156 carry different forced residues
modulo 30030. Each row provides a separate set of attainable starts.
The proof only needs the displayed witnesses, not an exhaustive search. -/
namespace PrimeWindows.Gap.Progression.JointCRT
open Finset Classical
noncomputable section

def small : Finset ℕ := {2,3,5,7,11,13}
theorem wheel13 : modulus small = 30030 := by decide +kernel

set_option maxHeartbeats 7200000
set_option maxRecDepth 8192

def mark0 : Tag := ⟨2263,([0,4,6,10,16,18,24,28,30,34,46,48,60,66,70,76,78,84,88,94,100,106,108,114,118,120,126,130,136,144,148,150,154,156] : List ℕ).toFinset⟩

theorem ok0 : goodTag small mark0 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark1 : Tag := ⟨2267,([0,2,6,12,14,20,24,26,30,42,44,56,62,66,72,74,80,84,90,96,102,104,110,114,116,122,126,132,140,144,146,150,152,156] : List ℕ).toFinset⟩

theorem ok1 : goodTag small mark1 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark2 : Tag := ⟨5767,([0,4,6,10,12,16,24,34,40,42,46,54,60,66,72,76,82,84,90,94,100,102,112,114,124,126,130,132,136,142,144,150,154,156] : List ℕ).toFinset⟩

theorem ok2 : goodTag small mark2 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark3 : Tag := ⟨5771,([0,2,6,8,12,20,30,36,38,42,50,56,62,68,72,78,80,86,90,96,98,108,110,120,122,126,128,132,138,140,146,150,152,156] : List ℕ).toFinset⟩

theorem ok3 : goodTag small mark3 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark4 : Tag := ⟨9157,([0,4,10,12,16,22,24,30,36,40,42,46,52,54,64,66,70,82,84,96,100,102,106,114,120,124,126,130,136,142,144,150,154,156] : List ℕ).toFinset⟩

theorem ok4 : goodTag small mark4 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark5 : Tag := ⟨10453,([0,4,6,10,16,18,24,28,34,36,46,48,58,60,66,70,76,78,84,88,94,100,106,108,114,120,126,130,136,144,148,150,154,156] : List ℕ).toFinset⟩

theorem ok5 : goodTag small mark5 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark6 : Tag := ⟨10457,([0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,110,116,122,126,132,140,144,146,150,152,156] : List ℕ).toFinset⟩

theorem ok6 : goodTag small mark6 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark7 : Tag := ⟨14737,([0,4,6,10,16,22,24,30,34,42,46,52,60,64,66,72,76,84,90,94,100,106,112,114,120,126,130,132,136,142,144,150,154,156] : List ℕ).toFinset⟩

theorem ok7 : goodTag small mark7 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark8 : Tag := ⟨14741,([0,2,6,12,18,20,26,30,38,42,48,56,60,62,68,72,80,86,90,96,102,108,110,116,122,126,128,132,138,140,146,150,152,156] : List ℕ).toFinset⟩

theorem ok8 : goodTag small mark8 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark9 : Tag := ⟨14743,([0,4,10,16,18,24,28,36,40,46,54,58,60,66,70,78,84,88,94,100,106,108,114,120,124,126,130,136,138,144,148,150,154,156] : List ℕ).toFinset⟩

theorem ok9 : goodTag small mark9 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark10 : Tag := ⟨15131,([0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156] : List ℕ).toFinset⟩

theorem ok10 : goodTag small mark10 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark11 : Tag := ⟨15133,([0,4,6,10,16,18,24,28,30,34,40,46,48,54,60,66,70,76,84,88,94,96,100,108,114,118,126,130,136,138,144,150,154,156] : List ℕ).toFinset⟩

theorem ok11 : goodTag small mark11 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark12 : Tag := ⟨15137,([0,2,6,12,14,20,24,26,30,36,42,44,50,56,62,66,72,80,84,90,92,96,104,110,114,122,126,132,134,140,146,150,152,156] : List ℕ).toFinset⟩

theorem ok12 : goodTag small mark12 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark13 : Tag := ⟨19417,([0,4,6,10,12,16,24,30,34,40,46,52,54,60,66,72,76,82,84,90,94,100,102,112,114,124,126,132,136,142,144,150,154,156] : List ℕ).toFinset⟩

theorem ok13 : goodTag small mark13 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark14 : Tag := ⟨19421,([0,2,6,8,12,20,26,30,36,42,48,50,56,62,68,72,78,80,86,90,96,98,108,110,120,122,128,132,138,140,146,150,152,156] : List ℕ).toFinset⟩

theorem ok14 : goodTag small mark14 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark15 : Tag := ⟨20717,([0,2,6,12,14,20,26,30,32,36,42,50,54,56,60,72,74,86,90,92,102,104,110,114,116,120,126,132,134,140,144,146,152,156] : List ℕ).toFinset⟩

theorem ok15 : goodTag small mark15 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark16 : Tag := ⟨24103,([0,4,6,10,16,18,24,28,30,34,36,46,48,58,60,66,70,76,78,84,88,94,100,106,114,118,120,126,136,144,148,150,154,156] : List ℕ).toFinset⟩

theorem ok16 : goodTag small mark16 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark17 : Tag := ⟨24107,([0,2,6,12,14,20,24,26,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,110,114,116,122,132,140,144,146,150,152,156] : List ℕ).toFinset⟩

theorem ok17 : goodTag small mark17 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark18 : Tag := ⟨27607,([0,4,6,10,12,16,24,30,34,40,42,46,52,54,60,66,72,76,82,84,90,94,100,112,114,126,130,132,136,142,144,150,154,156] : List ℕ).toFinset⟩

theorem ok18 : goodTag small mark18 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def mark19 : Tag := ⟨27611,([0,2,6,8,12,20,26,30,36,38,42,48,50,56,62,68,72,78,80,86,90,96,108,110,122,126,128,132,138,140,146,150,152,156] : List ℕ).toFinset⟩

theorem ok19 : goodTag small mark19 := by
  refine ⟨by decide +kernel,⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩,?_⟩
  unfold good
  decide +kernel

def patterns : List Tag := [mark0,mark1,mark2,mark3,mark4,mark5,mark6,mark7,mark8,mark9,mark10,mark11,mark12,mark13,mark14,mark15,mark16,mark17,mark18,mark19]

theorem all_fit : ∀ r ∈ patterns, goodTag small r := by
  intro r h
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19

theorem distinct : (patterns.map Tag.a).Nodup := by decide +kernel

theorem twenty : patterns.length = 20 := by decide +kernel

#print axioms all_fit
#print axioms distinct
end
end PrimeWindows.Gap.Progression.JointCRT
