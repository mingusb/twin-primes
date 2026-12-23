module
public import GapFreeRows

@[expose] public section


/-! Forty-four checked clusters. The numerical tags are pairwise
distinct modulo 30030. Each entry lists the 33 nearby sites only. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

def pack0 : Tag :=
  ⟨19,([0,4,10,12,18,22,24,28,34,40,42,48,52,54,60,64,70,78,82,84,88,90,94,108,112,118,120,130,132,138,144,148,154] : List ℕ).toFinset⟩

theorem data0 : Verified pack0 := by
  unfold Verified Clean good
  decide +kernel

def pack1 : Tag :=
  ⟨29,([0,2,8,12,14,18,24,30,32,38,42,44,50,54,60,68,72,74,78,80,84,98,102,108,110,120,122,128,134,138,144,150,152] : List ℕ).toFinset⟩

theorem data1 : Verified pack1 := by
  unfold Verified Clean good
  decide +kernel

def pack2 : Tag :=
  ⟨2263,([0,4,6,10,16,18,24,28,30,34,46,48,60,66,70,76,78,84,88,94,100,106,108,114,118,120,126,130,136,144,148,150,154] : List ℕ).toFinset⟩

theorem data2 : Verified pack2 := by
  unfold Verified Clean good
  decide +kernel

def pack3 : Tag :=
  ⟨2267,([0,2,6,12,14,20,24,26,30,42,44,56,62,66,72,74,80,84,90,96,102,104,110,114,116,122,126,132,140,144,146,150,152] : List ℕ).toFinset⟩

theorem data3 : Verified pack3 := by
  unfold Verified Clean good
  decide +kernel

def pack4 : Tag :=
  ⟨2269,([0,4,10,12,18,22,24,28,40,42,54,60,64,70,72,78,82,88,94,100,102,108,112,114,120,124,130,138,142,144,148,150,154] : List ℕ).toFinset⟩

theorem data4 : Verified pack4 := by
  unfold Verified Clean good
  decide +kernel

def pack5 : Tag :=
  ⟨5767,([0,4,6,10,12,16,24,34,40,42,46,54,60,66,72,76,82,84,90,94,100,102,112,114,124,126,130,132,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data5 : Verified pack5 := by
  unfold Verified Clean good
  decide +kernel

def pack6 : Tag :=
  ⟨5771,([0,2,6,8,12,20,30,36,38,42,50,56,62,68,72,78,80,86,90,96,98,108,110,120,122,126,128,132,138,140,146,150,152] : List ℕ).toFinset⟩

theorem data6 : Verified pack6 := by
  unfold Verified Clean good
  decide +kernel

def pack7 : Tag :=
  ⟨5773,([0,4,6,10,18,28,34,36,40,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,124,126,130,136,138,144,148,150,154] : List ℕ).toFinset⟩

theorem data7 : Verified pack7 := by
  unfold Verified Clean good
  decide +kernel

def pack8 : Tag :=
  ⟨6613,([0,6,10,18,24,28,34,36,40,46,48,54,60,66,70,76,78,84,88,90,94,96,106,118,120,124,126,136,138,144,148,150,154] : List ℕ).toFinset⟩

theorem data8 : Verified pack8 := by
  unfold Verified Clean good
  decide +kernel

def pack9 : Tag :=
  ⟨6949,([0,4,10,12,18,22,24,28,34,40,42,48,52,54,60,64,70,78,82,88,90,94,108,112,118,120,130,132,138,144,148,150,154] : List ℕ).toFinset⟩

theorem data9 : Verified pack9 := by
  unfold Verified Clean good
  decide +kernel

def pack10 : Tag :=
  ⟨9157,([0,4,10,12,16,22,24,30,36,40,42,46,52,54,64,66,70,82,84,96,100,102,106,114,120,124,126,130,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data10 : Verified pack10 := by
  unfold Verified Clean good
  decide +kernel

def pack11 : Tag :=
  ⟨9161,([0,6,8,12,18,20,26,32,36,38,42,48,50,60,62,66,78,80,92,96,98,102,110,116,120,122,126,132,138,140,146,150,152] : List ℕ).toFinset⟩

theorem data11 : Verified pack11 := by
  unfold Verified Clean good
  decide +kernel

def pack12 : Tag :=
  ⟨9169,([0,4,10,12,18,24,28,30,34,40,42,52,54,58,70,72,84,88,90,94,102,108,112,114,118,124,130,132,138,142,144,150,154] : List ℕ).toFinset⟩

theorem data12 : Verified pack12 := by
  unfold Verified Clean good
  decide +kernel

def pack13 : Tag :=
  ⟨10453,([0,4,6,10,16,18,24,28,34,36,46,48,58,60,66,70,76,78,84,88,94,100,106,108,114,120,126,130,136,144,148,150,154] : List ℕ).toFinset⟩

theorem data13 : Verified pack13 := by
  unfold Verified Clean good
  decide +kernel

def pack14 : Tag :=
  ⟨10457,([0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,110,116,122,126,132,140,144,146,150,152] : List ℕ).toFinset⟩

theorem data14 : Verified pack14 := by
  unfold Verified Clean good
  decide +kernel

def pack15 : Tag :=
  ⟨10459,([0,4,10,12,18,22,28,30,40,42,52,54,60,64,70,72,78,82,88,94,100,102,108,114,120,124,130,138,142,144,148,150,154] : List ℕ).toFinset⟩

theorem data15 : Verified pack15 := by
  unfold Verified Clean good
  decide +kernel

def pack16 : Tag :=
  ⟨11233,([0,4,6,10,18,24,28,34,36,40,46,48,54,60,66,70,76,78,84,88,94,96,106,118,120,124,126,136,138,144,148,150,154] : List ℕ).toFinset⟩

theorem data16 : Verified pack16 := by
  unfold Verified Clean good
  decide +kernel

def pack17 : Tag :=
  ⟨11509,([0,4,10,12,18,24,28,40,42,54,58,60,64,70,72,78,82,84,88,94,102,108,112,114,120,124,130,138,142,144,148,150,154] : List ℕ).toFinset⟩

theorem data17 : Verified pack17 := by
  unfold Verified Clean good
  decide +kernel

def pack18 : Tag :=
  ⟨14737,([0,4,6,10,16,22,24,30,34,42,46,52,60,64,66,72,76,84,90,94,100,106,112,114,120,126,130,132,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data18 : Verified pack18 := by
  unfold Verified Clean good
  decide +kernel

def pack19 : Tag :=
  ⟨14741,([0,2,6,12,18,20,26,30,38,42,48,56,60,62,68,72,80,86,90,96,102,108,110,116,122,126,128,132,138,140,146,150,152] : List ℕ).toFinset⟩

theorem data19 : Verified pack19 := by
  unfold Verified Clean good
  decide +kernel

def pack20 : Tag :=
  ⟨14743,([0,4,10,16,18,24,28,36,40,46,54,58,60,66,70,78,84,88,94,100,106,108,114,120,124,126,130,136,138,144,148,150,154] : List ℕ).toFinset⟩

theorem data20 : Verified pack20 := by
  unfold Verified Clean good
  decide +kernel

def pack21 : Tag :=
  ⟨14747,([0,6,12,14,20,24,32,36,42,50,54,56,62,66,74,80,84,90,96,102,104,110,116,120,122,126,132,134,140,144,146,150,152] : List ℕ).toFinset⟩

theorem data21 : Verified pack21 := by
  unfold Verified Clean good
  decide +kernel

def pack22 : Tag :=
  ⟨15131,([0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152] : List ℕ).toFinset⟩

theorem data22 : Verified pack22 := by
  unfold Verified Clean good
  decide +kernel

def pack23 : Tag :=
  ⟨15133,([0,4,6,10,16,18,24,28,30,34,40,46,48,54,60,66,70,76,84,88,94,96,100,108,114,118,126,130,136,138,144,150,154] : List ℕ).toFinset⟩

theorem data23 : Verified pack23 := by
  unfold Verified Clean good
  decide +kernel

def pack24 : Tag :=
  ⟨15137,([0,2,6,12,14,20,24,26,30,36,42,44,50,56,62,66,72,80,84,90,92,96,104,110,114,122,126,132,134,140,146,150,152] : List ℕ).toFinset⟩

theorem data24 : Verified pack24 := by
  unfold Verified Clean good
  decide +kernel

def pack25 : Tag :=
  ⟨15139,([0,4,10,12,18,22,24,28,34,40,42,48,54,60,64,70,78,82,88,90,94,102,108,112,120,124,130,132,138,144,148,150,154] : List ℕ).toFinset⟩

theorem data25 : Verified pack25 := by
  unfold Verified Clean good
  decide +kernel

def pack26 : Tag :=
  ⟨18367,([0,4,6,10,12,16,24,30,34,40,42,46,52,60,66,70,72,76,82,84,90,94,96,100,112,114,126,130,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data26 : Verified pack26 := by
  unfold Verified Clean good
  decide +kernel

def pack27 : Tag :=
  ⟨18643,([0,4,6,10,16,18,28,30,34,36,48,58,60,66,70,76,78,84,88,94,100,106,108,114,118,120,126,130,136,144,148,150,154] : List ℕ).toFinset⟩

theorem data27 : Verified pack27 := by
  unfold Verified Clean good
  decide +kernel

def pack28 : Tag :=
  ⟨19417,([0,4,6,10,12,16,24,30,34,40,46,52,54,60,66,72,76,82,84,90,94,100,102,112,114,124,126,132,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data28 : Verified pack28 := by
  unfold Verified Clean good
  decide +kernel

def pack29 : Tag :=
  ⟨19421,([0,2,6,8,12,20,26,30,36,42,48,50,56,62,68,72,78,80,86,90,96,98,108,110,120,122,128,132,138,140,146,150,152] : List ℕ).toFinset⟩

theorem data29 : Verified pack29 := by
  unfold Verified Clean good
  decide +kernel

def pack30 : Tag :=
  ⟨19423,([0,4,6,10,18,24,28,34,40,46,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,126,130,136,138,144,148,150,154] : List ℕ).toFinset⟩

theorem data30 : Verified pack30 := by
  unfold Verified Clean good
  decide +kernel

def pack31 : Tag :=
  ⟨20707,([0,4,10,12,16,22,24,30,36,40,42,46,52,60,64,66,70,82,84,96,100,102,112,114,120,124,126,130,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data31 : Verified pack31 := by
  unfold Verified Clean good
  decide +kernel

def pack32 : Tag :=
  ⟨20717,([0,2,6,12,14,20,26,30,32,36,42,50,54,56,60,72,74,86,90,92,102,104,110,114,116,120,126,132,134,140,144,146,152] : List ℕ).toFinset⟩

theorem data32 : Verified pack32 := by
  unfold Verified Clean good
  decide +kernel

def pack33 : Tag :=
  ⟨20719,([0,4,10,12,18,24,28,30,34,40,48,52,54,58,70,72,84,88,90,100,102,108,112,114,118,124,130,132,138,142,144,150,154] : List ℕ).toFinset⟩

theorem data33 : Verified pack33 := by
  unfold Verified Clean good
  decide +kernel

def pack34 : Tag :=
  ⟨22927,([0,4,6,10,16,22,24,34,36,42,46,60,64,66,72,76,84,90,94,100,102,106,112,114,120,126,130,132,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data34 : Verified pack34 := by
  unfold Verified Clean good
  decide +kernel

def pack35 : Tag :=
  ⟨23263,([0,4,6,10,16,18,28,30,34,36,48,58,60,64,66,70,76,78,84,88,94,100,106,108,114,118,120,126,130,136,144,148,154] : List ℕ).toFinset⟩

theorem data35 : Verified pack35 := by
  unfold Verified Clean good
  decide +kernel

def pack36 : Tag :=
  ⟨24103,([0,4,6,10,16,18,24,28,30,34,36,46,48,58,60,66,70,76,78,84,88,94,100,106,114,118,120,126,136,144,148,150,154] : List ℕ).toFinset⟩

theorem data36 : Verified pack36 := by
  unfold Verified Clean good
  decide +kernel

def pack37 : Tag :=
  ⟨24107,([0,2,6,12,14,20,24,26,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,110,114,116,122,132,140,144,146,150,152] : List ℕ).toFinset⟩

theorem data37 : Verified pack37 := by
  unfold Verified Clean good
  decide +kernel

def pack38 : Tag :=
  ⟨24109,([0,4,10,12,18,22,24,28,30,40,42,52,54,60,64,70,72,78,82,88,94,100,108,112,114,120,130,138,142,144,148,150,154] : List ℕ).toFinset⟩

theorem data38 : Verified pack38 := by
  unfold Verified Clean good
  decide +kernel

def pack39 : Tag :=
  ⟨27607,([0,4,6,10,12,16,24,30,34,40,42,46,52,54,60,66,72,76,82,84,90,94,100,112,114,126,130,132,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data39 : Verified pack39 := by
  unfold Verified Clean good
  decide +kernel

def pack40 : Tag :=
  ⟨27611,([0,2,6,8,12,20,26,30,36,38,42,48,50,56,62,68,72,78,80,86,90,96,108,110,122,126,128,132,138,140,146,150,152] : List ℕ).toFinset⟩

theorem data40 : Verified pack40 := by
  unfold Verified Clean good
  decide +kernel

def pack41 : Tag :=
  ⟨27613,([0,4,6,10,18,24,28,34,36,40,46,48,54,60,66,70,76,78,84,88,94,106,108,120,124,126,130,136,138,144,148,150,154] : List ℕ).toFinset⟩

theorem data41 : Verified pack41 := by
  unfold Verified Clean good
  decide +kernel

def pack42 : Tag :=
  ⟨29849,([0,2,8,14,18,24,30,32,42,44,50,54,68,72,74,78,80,84,92,98,102,108,110,114,120,122,128,134,138,140,144,150,152] : List ℕ).toFinset⟩

theorem data42 : Verified pack42 := by
  unfold Verified Clean good
  decide +kernel

def pack43 : Tag :=
  ⟨29857,([0,6,10,16,22,24,34,36,42,46,60,64,66,70,72,76,84,90,94,100,102,106,112,114,120,126,130,132,136,142,144,150,154] : List ℕ).toFinset⟩

theorem data43 : Verified pack43 := by
  unfold Verified Clean good
  decide +kernel

def clusters := [pack0,pack1,pack2,pack3,pack4,pack5,pack6,pack7,pack8,pack9,pack10,pack11,pack12,pack13,pack14,pack15,pack16,pack17,pack18,pack19,pack20,pack21,pack22,pack23,pack24,pack25,pack26,pack27,pack28,pack29,pack30,pack31,pack32,pack33,pack34,pack35,pack36,pack37,pack38,pack39,pack40,pack41,pack42,pack43]

theorem all_verified : ∀ r ∈ clusters, Verified r := by
  intro r h
  simp [clusters] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact data0
  · exact data1
  · exact data2
  · exact data3
  · exact data4
  · exact data5
  · exact data6
  · exact data7
  · exact data8
  · exact data9
  · exact data10
  · exact data11
  · exact data12
  · exact data13
  · exact data14
  · exact data15
  · exact data16
  · exact data17
  · exact data18
  · exact data19
  · exact data20
  · exact data21
  · exact data22
  · exact data23
  · exact data24
  · exact data25
  · exact data26
  · exact data27
  · exact data28
  · exact data29
  · exact data30
  · exact data31
  · exact data32
  · exact data33
  · exact data34
  · exact data35
  · exact data36
  · exact data37
  · exact data38
  · exact data39
  · exact data40
  · exact data41
  · exact data42
  · exact data43

theorem separate_tags : (clusters.map Tag.a).Nodup := by decide +kernel

set_option maxHeartbeats 36000000 in
theorem classes_calc : total side clusters = 191760 := by decide +kernel

def classSet := represented small side clusters

theorem class_count : 191760 ≤ classSet.card := by
  rw [← classes_calc]
  exact count_tags coprime_set pr (fun _ h => (all_verified _ h).1) separate_tags

#print axioms class_count

end
end PrimeWindows.Gap.Progression.Right
