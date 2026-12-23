module
public import GapStencil

@[expose] public section


namespace PrimeWindows.Gap.Progression.Mesh
open Finset Classical
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem shape0 : Stencil [(3,2),(5,2),(7,4),(11,4),(13,8),(17,6)] 91137767261984214328523 := by
  apply make_stencil _ ([2,8,10,14,20,22,28,34,38,40,44,50,52,62,64,68,80,82,94,98,100,104,112,118,122,124,128,134,140,142,148,152,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape1 : Stencil [(3,2),(5,4),(7,1),(11,7),(13,3)] 118818994207494238737107 := by
  apply make_stencil _ ([2,4,10,16,20,26,32,34,44,46,52,56,70,74,76,80,82,86,94,100,104,110,112,116,122,124,130,136,140,142,146,152,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape2 : Stencil [(3,2),(5,4),(7,1),(11,6),(13,1)] 119999730013767395807891 := by
  apply make_stencil _ ([2,4,10,14,16,20,26,32,34,40,44,46,52,56,62,70,74,76,80,82,86,100,104,110,112,122,124,130,136,140,146,152,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape3 : Stencil [(3,2),(5,1),(7,5),(11,9),(13,9),(17,12)] 124639212525960196597337 := by
  apply make_stencil _ ([2,4,8,14,16,22,28,32,34,38,44,52,56,58,62,74,76,88,92,94,104,106,112,116,118,122,128,134,136,142,146,148,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape4 : Stencil [(3,2),(5,1),(7,3),(11,6),(13,12)] 124648163403907819938907 := by
  apply make_stencil _ ([2,4,8,14,16,22,26,32,34,44,46,56,58,64,68,74,76,82,86,92,98,104,106,112,118,124,128,134,142,146,148,152,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape5 : Stencil [(3,2),(5,2),(7,6),(11,7),(13,5)] 128770134186485562315979 := by
  apply make_stencil _ ([2,4,8,10,14,22,28,32,38,44,50,52,58,64,70,74,80,82,88,92,98,100,110,112,122,124,130,134,140,142,148,152,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape6 : Stencil [(3,1),(5,2),(7,1),(11,5),(13,11),(17,14)] 196325458250579215423845 := by
  apply make_stencil _ ([0,4,10,12,18,24,28,30,34,40,42,52,54,58,70,72,84,88,90,94,102,108,112,114,118,124,130,132,138,142,144,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape7 : Stencil [(3,1),(5,2),(7,6),(11,2),(13,8)] 196361198711973986079085 := by
  apply make_stencil _ ([0,4,10,12,18,22,28,30,40,42,52,54,60,64,70,72,78,82,88,94,100,102,108,114,120,124,130,138,142,144,148,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape8 : Stencil [(3,1),(5,2),(7,2),(11,8),(13,8)] 196394640188812164241709 := by
  apply make_stencil _ ([0,4,10,12,18,22,24,28,34,40,42,48,54,60,64,70,78,82,88,90,94,102,108,112,120,124,130,132,138,144,148,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape9 : Stencil [(3,1),(5,4),(7,6),(11,6),(13,4),(17,2)] 196684610097658320835173 := by
  apply make_stencil _ ([0,4,10,12,16,22,24,30,36,40,42,46,52,60,64,66,70,82,84,96,100,102,112,114,120,124,126,130,136,142,144,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape10 : Stencil [(3,1),(5,3),(7,2),(11,3),(13,1)] 212849081842284955587373 := by
  apply make_stencil _ ([0,4,6,10,18,24,28,34,40,46,48,54,60,66,70,76,78,84,88,94,96,106,108,118,120,126,130,136,138,144,148,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape11 : Stencil [(3,1),(5,4),(7,5),(11,3),(13,7)] 213213325131553101208165 := by
  apply make_stencil _ ([0,4,6,10,16,22,24,30,34,42,46,52,60,64,66,72,76,84,90,94,100,106,112,114,120,126,130,132,136,142,144,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape12 : Stencil [(3,1),(5,3),(7,5),(11,8),(13,1)] 213439809153782556807725 := by
  apply make_stencil _ ([0,4,6,10,16,18,24,28,34,36,46,48,58,60,66,70,76,78,84,88,94,100,106,108,114,120,126,130,136,144,148,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape13 : Stencil [(3,1),(5,4),(7,1),(11,9),(13,7)] 215500794545071427996261 := by
  apply make_stencil _ ([0,4,6,10,12,16,24,30,34,40,46,52,54,60,66,72,76,82,84,90,94,100,102,112,114,124,126,132,136,142,144,150,154] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape14 : Stencil [(3,0),(5,2),(7,6),(11,5),(13,1)] 237637988414988477474214 := by
  apply make_stencil _ ([0,2,8,14,18,24,30,32,42,44,50,54,68,72,74,78,80,84,92,98,102,108,110,114,120,122,128,134,138,140,144,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape15 : Stencil [(3,0),(5,2),(7,6),(11,4),(13,12)] 239999460027534791615782 := by
  apply make_stencil _ ([0,2,8,12,14,18,24,30,32,38,42,44,50,54,60,68,72,74,78,80,84,98,102,108,110,120,122,128,134,138,144,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape16 : Stencil [(3,0),(5,4),(7,1),(11,4),(13,10)] 249296326807815639877814 := by
  apply make_stencil _ ([0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,110,116,122,126,132,140,144,146,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel

theorem shape17 : Stencil [(3,0),(5,0),(7,4),(11,5),(13,3)] 257540268372971124631958 := by
  apply make_stencil _ ([0,2,6,8,12,20,26,30,36,42,48,50,56,62,68,72,78,80,86,90,96,98,108,110,120,122,128,132,138,140,146,150,152] : List ℕ).toFinset 154
  all_goals decide +kernel
end
end PrimeWindows.Gap.Progression.Mesh
