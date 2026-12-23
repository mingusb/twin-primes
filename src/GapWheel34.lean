import GapResidueCap

/-! The 24 primes between 31 and 156 absent from qstep. The proof
computes each exclusion set on the actual thirty-four marks. -/
namespace PrimeWindows.Gap.Flanks
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem wheel37 {Z : ℕ} (z : 37 ≤ Z) : WheelCap h34 Z 541713883841130 10 := by
  exact WheelCap.step (p:=37) (s:=10) (seed_wheel h34 Z) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel41 {Z : ℕ} (z : 41 ≤ Z) : WheelCap h34 Z 22210269237486330 130 := by
  exact WheelCap.step (p:=41) (s:=13) (wheel37 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel43 {Z : ℕ} (z : 43 ≤ Z) : WheelCap h34 Z 955041577211912190 1690 := by
  exact WheelCap.step (p:=43) (s:=13) (wheel41 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel47 {Z : ℕ} (z : 47 ≤ Z) : WheelCap h34 Z 44886954128959872930 28730 := by
  exact WheelCap.step (p:=47) (s:=17) (wheel43 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel53 {Z : ℕ} (z : 53 ≤ Z) : WheelCap h34 Z 2379008568834873265290 603330 := by
  exact WheelCap.step (p:=53) (s:=21) (wheel47 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel59 {Z : ℕ} (z : 59 ≤ Z) : WheelCap h34 Z 140361505561257522652110 16289910 := by
  exact WheelCap.step (p:=59) (s:=27) (wheel53 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel61 {Z : ℕ} (z : 61 ≤ Z) : WheelCap h34 Z 8562051839236708881778710 488697300 := by
  exact WheelCap.step (p:=61) (s:=30) (wheel59 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel67 {Z : ℕ} (z : 67 ≤ Z) : WheelCap h34 Z 573657473228859495079173570 17104405500 := by
  exact WheelCap.step (p:=67) (s:=35) (wheel61 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel71 {Z : ℕ} (z : 71 ≤ Z) : WheelCap h34 Z 40729680599249024150621323470 667071814500 := by
  exact WheelCap.step (p:=71) (s:=39) (wheel67 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel79 {Z : ℕ} (z : 79 ≤ Z) : WheelCap h34 Z 3217644767340672907899084554130 30018231652500 := by
  exact WheelCap.step (p:=79) (s:=45) (wheel71 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel83 {Z : ℕ} (z : 83 ≤ Z) : WheelCap h34 Z 267064515689275851355624017992790 1470893350972500 := by
  exact WheelCap.step (p:=83) (s:=49) (wheel79 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel89 {Z : ℕ} (z : 89 ≤ Z) : WheelCap h34 Z 23768741896345550770650537601358310 80899134303487500 := by
  exact WheelCap.step (p:=89) (s:=55) (wheel83 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel97 {Z : ℕ} (z : 97 ≤ Z) : WheelCap h34 Z 2305567963945518424753102147331756070 5096645461119712500 := by
  exact WheelCap.step (p:=97) (s:=63) (wheel89 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel101 {Z : ℕ} (z : 101 ≤ Z) : WheelCap h34 Z 232862364358497360900063316880507363070 341475245895020737500 := by
  exact WheelCap.step (p:=101) (s:=67) (wheel97 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel103 {Z : ℕ} (z : 103 ≤ Z) : WheelCap h34 Z 23984823528925228172706521638692258396210 23561791966756430887500 := by
  exact WheelCap.step (p:=103) (s:=69) (wheel101 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel107 {Z : ℕ} (z : 107 ≤ Z) : WheelCap h34 Z 2566376117594999414479597815340071648394470 1720010813573219454787500 := by
  exact WheelCap.step (p:=107) (s:=73) (wheel103 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel109 {Z : ℕ} (z : 109 ≤ Z) : WheelCap h34 Z 279734996817854936178276161872067809674997230 129000811017991459109062500 := by
  exact WheelCap.step (p:=109) (s:=75) (wheel107 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel113 {Z : ℕ} (z : 113 ≤ Z) : WheelCap h34 Z 31610054640417607788145206291543662493274686990 10191064070421325269615937500 := by
  exact WheelCap.step (p:=113) (s:=79) (wheel109 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel127 {Z : ℕ} (z : 127 ≤ Z) : WheelCap h34 Z 4014476939333036189094441199026045136645885247730 947768958549183250074282187500 := by
  exact WheelCap.step (p:=127) (s:=93) (wheel113 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel131 {Z : ℕ} (z : 131 ≤ Z) : WheelCap h34 Z 525896479052627740771371797072411912900610967452630 91933588979270775257205372187500 := by
  exact WheelCap.step (p:=131) (s:=97) (wheel127 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel137 {Z : ℕ} (z : 137 ≤ Z) : WheelCap h34 Z 72047817630210000485677936198920432067383702541010310 9469159664864889851492153335312500 := by
  exact WheelCap.step (p:=137) (s:=103) (wheel131 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel139 {Z : ℕ} (z : 139 ≤ Z) : WheelCap h34 Z 10014646650599190067509233131649940057366334653200433090 994261764810813434406676100207812500 := by
  exact WheelCap.step (p:=139) (s:=105) (wheel137 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel149 {Z : ℕ} (z : 149 ≤ Z) : WheelCap h34 Z 1492182350939279320058875736615841068547583863326864530410 114340102953243544956767751523898437500 := by
  exact WheelCap.step (p:=149) (s:=115) (wheel139 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem wheel151 {Z : ℕ} (z : 151 ≤ Z) : WheelCap h34 Z 225319534991831177328890236228992001350685163362356544091910 13377792045529494759941826928296117187500 := by
  exact WheelCap.step (p:=151) (s:=117) (wheel149 (by omega)) (by decide +kernel)
    (by decide) (by decide +kernel) z (by decide +kernel)

theorem coefficient_drop :
    1150392 * 13377792045529494759941826928296117187500 * qstep < 225319534991831177328890236228992001350685163362356544091910 ∧ 225319534991831177328890236228992001350685163362356544091910 < 1150393 * 13377792045529494759941826928296117187500 * qstep := by decide +kernel

#print axioms wheel151
#print axioms coefficient_drop
end PrimeWindows.Gap.Flanks
