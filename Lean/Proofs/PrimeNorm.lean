module
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section


namespace PrimeWindows.Brun.Pole.Product
set_option maxRecDepth 15000
set_option maxHeartbeats 24000000

/-- Every selected integer has no divisor between 2 and its square root.
The factorial cutoff is fixed for all but the smallest arguments. -/
def passes (p : ℕ) : Prop := p.gcd (min 1500 (p-1)).factorial = 1
instance (p : ℕ) : Decidable (passes p) := Nat.decEq _ 1

def single (a p : ℕ) : ℕ :=
  if passes p then a+a/(p*(p-2)) else a

def run (lo value : ℕ) : ℕ → ℕ
  | 0 => value
  | k+1 => single (run lo value k) (lo+k)

theorem prime {p : ℕ} (h : passes p) (a : 8 ≤ p) (b : p < 2250000) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m t z w
  have e := (Nat.sqrt_lt (m:=p) (n:=1500)).mpr b
  have s := (Nat.sqrt_lt (m:=p) (n:=p)).mpr (by
    have q := Nat.mul_le_mul_left p (show 2 ≤ p by omega)
    omega)
  have v := Nat.dvd_factorial (m:=m) (n:=min 1500 (p-1)) (by omega) (by omega)
  have k := Nat.dvd_gcd w v
  unfold passes at h
  rw [h] at k
  have a1 := Nat.eq_one_of_dvd_one k
  omega

def advance : ℕ → ℕ
  | 0 => 10^20
  | n+1 => run (8+10000*n) (advance n) 10000

theorem block1 : advance 1 = 103548407344950890452 := by
  rw [advance]
  decide +kernel
theorem block2 : advance 2 = 103548945139609198517 := by
  rw [advance,block1]
  decide +kernel
theorem block3 : advance 3 = 103549115758218957616 := by
  rw [advance,block2]
  decide +kernel
theorem block4 : advance 4 = 103549198599334611554 := by
  rw [advance,block3]
  decide +kernel
theorem block5 : advance 5 = 103549246774149629653 := by
  rw [advance,block4]
  decide +kernel
theorem block6 : advance 6 = 103549278647137694963 := by
  rw [advance,block5]
  decide +kernel
theorem block7 : advance 7 = 103549300355487439479 := by
  rw [advance,block6]
  decide +kernel
theorem block8 : advance 8 = 103549317019848594757 := by
  rw [advance,block7]
  decide +kernel
theorem block9 : advance 9 = 103549329651942196806 := by
  rw [advance,block8]
  decide +kernel
theorem block10 : advance 10 = 103549339759003370444 := by
  rw [advance,block9]
  decide +kernel
theorem block11 : advance 11 = 103549347851590231677 := by
  rw [advance,block10]
  decide +kernel
theorem block12 : advance 12 = 103549354500304169953 := by
  rw [advance,block11]
  decide +kernel
theorem block13 : advance 13 = 103549360204430041815 := by
  rw [advance,block12]
  decide +kernel
theorem block14 : advance 14 = 103549365039226912904 := by
  rw [advance,block13]
  decide +kernel
theorem block15 : advance 15 = 103549369174384550705 := by
  rw [advance,block14]
  decide +kernel
theorem block16 : advance 16 = 103549372779392862514 := by
  rw [advance,block15]
  decide +kernel
theorem block17 : advance 17 = 103549375879029264325 := by
  rw [advance,block16]
  decide +kernel
theorem block18 : advance 18 = 103549378739665954399 := by
  rw [advance,block17]
  decide +kernel
theorem block19 : advance 19 = 103549381237928456840 := by
  rw [advance,block18]
  decide +kernel
theorem block20 : advance 20 = 103549383458009282558 := by
  rw [advance,block19]
  decide +kernel
theorem block21 : advance 21 = 103549385482683535394 := by
  rw [advance,block20]
  decide +kernel
theorem block22 : advance 22 = 103549387299576153775 := by
  rw [advance,block21]
  decide +kernel
theorem block23 : advance 23 = 103549388976344598309 := by
  rw [advance,block22]
  decide +kernel
theorem block24 : advance 24 = 103549390446880311357 := by
  rw [advance,block23]
  decide +kernel
theorem block25 : advance 25 = 103549391866953162650 := by
  rw [advance,block24]
  decide +kernel
theorem block26 : advance 26 = 103549393129955393761 := by
  rw [advance,block25]
  decide +kernel
theorem block27 : advance 27 = 103549394316640519377 := by
  rw [advance,block26]
  decide +kernel
theorem block28 : advance 28 = 103549395399052871576 := by
  rw [advance,block27]
  decide +kernel
theorem block29 : advance 29 = 103549396408263292046 := by
  rw [advance,block28]
  decide +kernel
theorem block30 : advance 30 = 103549397329760858062 := by
  rw [advance,block29]
  decide +kernel
theorem block31 : advance 31 = 103549398223067373486 := by
  rw [advance,block30]
  decide +kernel
theorem block32 : advance 32 = 103549399066052542140 := by
  rw [advance,block31]
  decide +kernel
theorem block33 : advance 33 = 103549399846617992233 := by
  rw [advance,block32]
  decide +kernel
theorem block34 : advance 34 = 103549400565809864475 := by
  rw [advance,block33]
  decide +kernel
theorem block35 : advance 35 = 103549401257530697287 := by
  rw [advance,block34]
  decide +kernel
theorem block36 : advance 36 = 103549401898638543988 := by
  rw [advance,block35]
  decide +kernel
theorem block37 : advance 37 = 103549402493388628040 := by
  rw [advance,block36]
  decide +kernel
theorem block38 : advance 38 = 103549403065435305251 := by
  rw [advance,block37]
  decide +kernel
theorem block39 : advance 39 = 103549403601920053238 := by
  rw [advance,block38]
  decide +kernel
theorem block40 : advance 40 = 103549404127771176086 := by
  rw [advance,block39]
  decide +kernel
theorem block41 : advance 41 = 103549404603569948755 := by
  rw [advance,block40]
  decide +kernel
theorem block42 : advance 42 = 103549405070710019829 := by
  rw [advance,block41]
  decide +kernel
theorem block43 : advance 43 = 103549405513229631609 := by
  rw [advance,block42]
  decide +kernel
theorem block44 : advance 44 = 103549405939159527922 := by
  rw [advance,block43]
  decide +kernel
theorem block45 : advance 45 = 103549406339925425395 := by
  rw [advance,block44]
  decide +kernel
theorem block46 : advance 46 = 103549406715748550665 := by
  rw [advance,block45]
  decide +kernel
theorem block47 : advance 47 = 103549407082065015917 := by
  rw [advance,block46]
  decide +kernel
theorem block48 : advance 48 = 103549407441098244788 := by
  rw [advance,block47]
  decide +kernel
theorem block49 : advance 49 = 103549407776978514174 := by
  rw [advance,block48]
  decide +kernel
theorem block50 : advance 50 = 103549408102371248193 := by
  rw [advance,block49]
  decide +kernel
theorem block51 : advance 51 = 103549408408536928323 := by
  rw [advance,block50]
  decide +kernel
theorem block52 : advance 52 = 103549408708731363349 := by
  rw [advance,block51]
  decide +kernel
theorem block53 : advance 53 = 103549408995800886773 := by
  rw [advance,block52]
  decide +kernel
theorem block54 : advance 54 = 103549409266102132649 := by
  rw [advance,block53]
  decide +kernel
theorem block55 : advance 55 = 103549409527928768574 := by
  rw [advance,block54]
  decide +kernel
theorem block56 : advance 56 = 103549409779752110135 := by
  rw [advance,block55]
  decide +kernel
theorem block57 : advance 57 = 103549410022416666595 := by
  rw [advance,block56]
  decide +kernel
theorem block58 : advance 58 = 103549410263299215532 := by
  rw [advance,block57]
  decide +kernel
theorem block59 : advance 59 = 103549410493869149971 := by
  rw [advance,block58]
  decide +kernel
theorem block60 : advance 60 = 103549410712366630656 := by
  rw [advance,block59]
  decide +kernel
theorem block61 : advance 61 = 103549410928215859015 := by
  rw [advance,block60]
  decide +kernel
theorem block62 : advance 62 = 103549411134091858670 := by
  rw [advance,block61]
  decide +kernel
theorem block63 : advance 63 = 103549411327103297339 := by
  rw [advance,block62]
  decide +kernel
theorem block64 : advance 64 = 103549411515648355937 := by
  rw [advance,block63]
  decide +kernel
theorem block65 : advance 65 = 103549411703773991471 := by
  rw [advance,block64]
  decide +kernel
theorem block66 : advance 66 = 103549411880909606457 := by
  rw [advance,block65]
  decide +kernel
theorem block67 : advance 67 = 103549412055399442586 := by
  rw [advance,block66]
  decide +kernel
theorem block68 : advance 68 = 103549412226747454403 := by
  rw [advance,block67]
  decide +kernel
theorem block69 : advance 69 = 103549412392464097093 := by
  rw [advance,block68]
  decide +kernel
theorem block70 : advance 70 = 103549412548752132322 := by
  rw [advance,block69]
  decide +kernel
theorem block71 : advance 71 = 103549412707500044166 := by
  rw [advance,block70]
  decide +kernel
theorem block72 : advance 72 = 103549412854179766039 := by
  rw [advance,block71]
  decide +kernel
theorem block73 : advance 73 = 103549413003919214614 := by
  rw [advance,block72]
  decide +kernel
theorem block74 : advance 74 = 103549413145933876369 := by
  rw [advance,block73]
  decide +kernel
theorem block75 : advance 75 = 103549413277822786736 := by
  rw [advance,block74]
  decide +kernel
theorem block76 : advance 76 = 103549413412439485332 := by
  rw [advance,block75]
  decide +kernel
theorem block77 : advance 77 = 103549413545866623784 := by
  rw [advance,block76]
  decide +kernel
theorem block78 : advance 78 = 103549413672590850905 := by
  rw [advance,block77]
  decide +kernel
theorem block79 : advance 79 = 103549413796781736529 := by
  rw [advance,block78]
  decide +kernel
theorem block80 : advance 80 = 103549413918698261383 := by
  rw [advance,block79]
  decide +kernel
theorem block81 : advance 81 = 103549414035682411115 := by
  rw [advance,block80]
  decide +kernel
theorem block82 : advance 82 = 103549414149959893208 := by
  rw [advance,block81]
  decide +kernel
theorem block83 : advance 83 = 103549414263482287185 := by
  rw [advance,block82]
  decide +kernel
theorem block84 : advance 84 = 103549414371622410702 := by
  rw [advance,block83]
  decide +kernel
theorem block85 : advance 85 = 103549414477059435806 := by
  rw [advance,block84]
  decide +kernel
theorem block86 : advance 86 = 103549414579759558405 := by
  rw [advance,block85]
  decide +kernel
theorem block87 : advance 87 = 103549414684110542161 := by
  rw [advance,block86]
  decide +kernel
theorem block88 : advance 88 = 103549414782693416414 := by
  rw [advance,block87]
  decide +kernel
theorem block89 : advance 89 = 103549414879343535916 := by
  rw [advance,block88]
  decide +kernel
theorem block90 : advance 90 = 103549414972430905370 := by
  rw [advance,block89]
  decide +kernel
theorem block91 : advance 91 = 103549415067349982383 := by
  rw [advance,block90]
  decide +kernel
theorem block92 : advance 92 = 103549415154778117234 := by
  rw [advance,block91]
  decide +kernel
theorem block93 : advance 93 = 103549415244340290446 := by
  rw [advance,block92]
  decide +kernel
theorem block94 : advance 94 = 103549415329030754593 := by
  rw [advance,block93]
  decide +kernel
theorem block95 : advance 95 = 103549415412299266043 := by
  rw [advance,block94]
  decide +kernel
theorem block96 : advance 96 = 103549415493035521709 := by
  rw [advance,block95]
  decide +kernel
theorem block97 : advance 97 = 103549415574442605746 := by
  rw [advance,block96]
  decide +kernel
theorem block98 : advance 98 = 103549415652566903690 := by
  rw [advance,block97]
  decide +kernel
theorem block99 : advance 99 = 103549415728449795437 := by
  rw [advance,block98]
  decide +kernel
theorem block100 : advance 100 = 103549415803861596319 := by
  rw [advance,block99]
  decide +kernel
theorem block101 : advance 101 = 103549415881058772331 := by
  rw [advance,block100]
  decide +kernel
theorem block102 : advance 102 = 103549415953422147758 := by
  rw [advance,block101]
  decide +kernel
theorem block103 : advance 103 = 103549416025377036367 := by
  rw [advance,block102]
  decide +kernel
theorem block104 : advance 104 = 103549416093146107219 := by
  rw [advance,block103]
  decide +kernel
theorem block105 : advance 105 = 103549416162466879793 := by
  rw [advance,block104]
  decide +kernel
theorem block106 : advance 106 = 103549416227397963983 := by
  rw [advance,block105]
  decide +kernel
theorem block107 : advance 107 = 103549416292758323528 := by
  rw [advance,block106]
  decide +kernel
theorem block108 : advance 108 = 103549416357541321117 := by
  rw [advance,block107]
  decide +kernel
theorem block109 : advance 109 = 103549416419657685993 := by
  rw [advance,block108]
  decide +kernel
theorem block110 : advance 110 = 103549416483319853932 := by
  rw [advance,block109]
  decide +kernel
theorem block111 : advance 111 = 103549416545820555417 := by
  rw [advance,block110]
  decide +kernel
theorem block112 : advance 112 = 103549416605470781270 := by
  rw [advance,block111]
  decide +kernel
theorem block113 : advance 113 = 103549416664130915318 := by
  rw [advance,block112]
  decide +kernel
theorem block114 : advance 114 = 103549416721851103629 := by
  rw [advance,block113]
  decide +kernel
theorem block115 : advance 115 = 103549416777139434956 := by
  rw [advance,block114]
  decide +kernel
theorem block116 : advance 116 = 103549416833650966270 := by
  rw [advance,block115]
  decide +kernel
theorem block117 : advance 117 = 103549416889738436119 := by
  rw [advance,block116]
  decide +kernel
theorem block118 : advance 118 = 103549416944109484293 := by
  rw [advance,block117]
  decide +kernel
theorem block119 : advance 119 = 103549416998313594546 := by
  rw [advance,block118]
  decide +kernel
theorem block120 : advance 120 = 103549417050087352377 := by
  rw [advance,block119]
  decide +kernel
theorem block121 : advance 121 = 103549417098296145571 := by
  rw [advance,block120]
  decide +kernel
theorem block122 : advance 122 = 103549417150413626893 := by
  rw [advance,block121]
  decide +kernel
theorem block123 : advance 123 = 103549417198226730927 := by
  rw [advance,block122]
  decide +kernel
theorem block124 : advance 124 = 103549417245407197938 := by
  rw [advance,block123]
  decide +kernel
theorem block125 : advance 125 = 103549417293766586641 := by
  rw [advance,block124]
  decide +kernel
theorem block126 : advance 126 = 103549417340569403866 := by
  rw [advance,block125]
  decide +kernel
theorem block127 : advance 127 = 103549417387095223624 := by
  rw [advance,block126]
  decide +kernel
theorem block128 : advance 128 = 103549417432260601286 := by
  rw [advance,block127]
  decide +kernel
theorem block129 : advance 129 = 103549417477533233098 := by
  rw [advance,block128]
  decide +kernel
theorem block130 : advance 130 = 103549417520074503398 := by
  rw [advance,block129]
  decide +kernel
theorem block131 : advance 131 = 103549417563186519363 := by
  rw [advance,block130]
  decide +kernel
theorem block132 : advance 132 = 103549417605286215113 := by
  rw [advance,block131]
  decide +kernel
theorem block133 : advance 133 = 103549417647463913652 := by
  rw [advance,block132]
  decide +kernel
theorem block134 : advance 134 = 103549417688364353404 := by
  rw [advance,block133]
  decide +kernel
theorem block135 : advance 135 = 103549417728041393258 := by
  rw [advance,block134]
  decide +kernel
theorem block136 : advance 136 = 103549417768257469072 := by
  rw [advance,block135]
  decide +kernel
theorem block137 : advance 137 = 103549417807662342276 := by
  rw [advance,block136]
  decide +kernel
theorem block138 : advance 138 = 103549417847309900218 := by
  rw [advance,block137]
  decide +kernel
theorem block139 : advance 139 = 103549417884826466666 := by
  rw [advance,block138]
  decide +kernel
theorem block140 : advance 140 = 103549417924194134536 := by
  rw [advance,block139]
  decide +kernel
theorem block141 : advance 141 = 103549417959860884102 := by
  rw [advance,block140]
  decide +kernel
theorem block142 : advance 142 = 103549417995085233744 := by
  rw [advance,block141]
  decide +kernel
theorem block143 : advance 143 = 103549418031697341685 := by
  rw [advance,block142]
  decide +kernel
theorem block144 : advance 144 = 103549418068054951456 := by
  rw [advance,block143]
  decide +kernel
theorem block145 : advance 145 = 103549418102867394587 := by
  rw [advance,block144]
  decide +kernel
theorem block146 : advance 146 = 103549418137207828567 := by
  rw [advance,block145]
  decide +kernel
theorem block147 : advance 147 = 103549418171709092024 := by
  rw [advance,block146]
  decide +kernel
theorem block148 : advance 148 = 103549418205305346308 := by
  rw [advance,block147]
  decide +kernel
theorem block149 : advance 149 = 103549418238407886505 := by
  rw [advance,block148]
  decide +kernel
theorem block150 : advance 150 = 103549418270753021481 := by
  rw [advance,block149]
  decide +kernel
theorem block151 : advance 151 = 103549418304129069374 := by
  rw [advance,block150]
  decide +kernel
theorem block152 : advance 152 = 103549418335847883241 := by
  rw [advance,block151]
  decide +kernel
theorem block153 : advance 153 = 103549418366569308883 := by
  rw [advance,block152]
  decide +kernel
theorem block154 : advance 154 = 103549418396757026738 := by
  rw [advance,block153]
  decide +kernel
theorem block155 : advance 155 = 103549418426991044499 := by
  rw [advance,block154]
  decide +kernel
theorem block156 : advance 156 = 103549418457564980619 := by
  rw [advance,block155]
  decide +kernel
theorem block157 : advance 157 = 103549418486355955206 := by
  rw [advance,block156]
  decide +kernel
theorem block158 : advance 158 = 103549418515620544575 := by
  rw [advance,block157]
  decide +kernel
theorem block159 : advance 159 = 103549418544141524885 := by
  rw [advance,block158]
  decide +kernel
theorem block160 : advance 160 = 103549418571656352869 := by
  rw [advance,block159]
  decide +kernel
theorem block161 : advance 161 = 103549418600563867655 := by
  rw [advance,block160]
  decide +kernel
theorem block162 : advance 162 = 103549418628155632435 := by
  rw [advance,block161]
  decide +kernel
theorem block163 : advance 163 = 103549418655957352363 := by
  rw [advance,block162]
  decide +kernel
theorem block164 : advance 164 = 103549418682767128379 := by
  rw [advance,block163]
  decide +kernel
theorem block165 : advance 165 = 103549418709284967507 := by
  rw [advance,block164]
  decide +kernel
theorem block166 : advance 166 = 103549418735788883315 := by
  rw [advance,block165]
  decide +kernel
theorem block167 : advance 167 = 103549418762528563064 := by
  rw [advance,block166]
  decide +kernel
theorem block168 : advance 168 = 103549418788397211605 := by
  rw [advance,block167]
  decide +kernel
theorem block169 : advance 169 = 103549418813016155750 := by
  rw [advance,block168]
  decide +kernel
theorem block170 : advance 170 = 103549418838712793865 := by
  rw [advance,block169]
  decide +kernel
theorem block171 : advance 171 = 103549418863504701907 := by
  rw [advance,block170]
  decide +kernel
theorem block172 : advance 172 = 103549418887655792158 := by
  rw [advance,block171]
  decide +kernel
theorem block173 : advance 173 = 103549418911666272205 := by
  rw [advance,block172]
  decide +kernel
theorem block174 : advance 174 = 103549418935364581753 := by
  rw [advance,block173]
  decide +kernel
theorem block175 : advance 175 = 103549418959369702165 := by
  rw [advance,block174]
  decide +kernel
theorem block176 : advance 176 = 103549418982369372689 := by
  rw [advance,block175]
  decide +kernel
theorem block177 : advance 177 = 103549419004969747445 := by
  rw [advance,block176]
  decide +kernel
theorem block178 : advance 178 = 103549419028040877983 := by
  rw [advance,block177]
  decide +kernel
theorem block179 : advance 179 = 103549419050305605367 := by
  rw [advance,block178]
  decide +kernel
theorem block180 : advance 180 = 103549419073220550142 := by
  rw [advance,block179]
  decide +kernel
theorem block181 : advance 181 = 103549419095625255691 := by
  rw [advance,block180]
  decide +kernel
theorem block182 : advance 182 = 103549419116718374392 := by
  rw [advance,block181]
  decide +kernel
theorem block183 : advance 183 = 103549419139041537252 := by
  rw [advance,block182]
  decide +kernel
theorem block184 : advance 184 = 103549419159802210083 := by
  rw [advance,block183]
  decide +kernel
theorem block185 : advance 185 = 103549419181126432652 := by
  rw [advance,block184]
  decide +kernel
theorem block186 : advance 186 = 103549419202431585156 := by
  rw [advance,block185]
  decide +kernel
theorem block187 : advance 187 = 103549419223331434045 := by
  rw [advance,block186]
  decide +kernel
theorem block188 : advance 188 = 103549419243625857433 := by
  rw [advance,block187]
  decide +kernel
theorem block189 : advance 189 = 103549419263938780065 := by
  rw [advance,block188]
  decide +kernel
theorem block190 : advance 190 = 103549419283866550473 := by
  rw [advance,block189]
  decide +kernel
theorem block191 : advance 191 = 103549419303524579859 := by
  rw [advance,block190]
  decide +kernel
theorem block192 : advance 192 = 103549419323207142823 := by
  rw [advance,block191]
  decide +kernel
theorem block193 : advance 193 = 103549419343045721690 := by
  rw [advance,block192]
  decide +kernel
theorem block194 : advance 194 = 103549419361988426357 := by
  rw [advance,block193]
  decide +kernel
theorem block195 : advance 195 = 103549419380931321058 := by
  rw [advance,block194]
  decide +kernel
theorem block196 : advance 196 = 103549419399463558744 := by
  rw [advance,block195]
  decide +kernel
theorem block197 : advance 197 = 103549419417513844193 := by
  rw [advance,block196]
  decide +kernel
theorem block198 : advance 198 = 103549419435299057520 := by
  rw [advance,block197]
  decide +kernel
theorem block199 : advance 199 = 103549419453460943191 := by
  rw [advance,block198]
  decide +kernel
theorem block200 : advance 200 = 103549419472037570160 := by
  rw [advance,block199]
  decide +kernel
theorem block201 : advance 201 = 103549419490170135953 := by
  rw [advance,block200]
  decide +kernel
theorem block202 : advance 202 = 103549419507818112423 := by
  rw [advance,block201]
  decide +kernel
theorem block203 : advance 203 = 103549419525266958555 := by
  rw [advance,block202]
  decide +kernel
theorem block204 : advance 204 = 103549419542520625533 := by
  rw [advance,block203]
  decide +kernel
theorem block205 : advance 205 = 103549419559160754480 := by
  rw [advance,block204]
  decide +kernel
theorem block206 : advance 206 = 103549419576201248123 := by
  rw [advance,block205]
  decide +kernel
theorem block207 : advance 207 = 103549419593053021831 := by
  rw [advance,block206]
  decide +kernel
theorem block208 : advance 208 = 103549419609261597959 := by
  rw [advance,block207]
  decide +kernel
theorem block209 : advance 209 = 103549419625600707215 := by
  rw [advance,block208]
  decide +kernel
theorem block210 : advance 210 = 103549419641502244320 := by
  rw [advance,block209]
  decide +kernel
theorem block211 : advance 211 = 103549419657838011684 := by
  rw [advance,block210]
  decide +kernel
theorem block212 : advance 212 = 103549419673625710215 := by
  rw [advance,block211]
  decide +kernel
theorem block213 : advance 213 = 103549419689630269576 := by
  rw [advance,block212]
  decide +kernel
theorem block214 : advance 214 = 103549419704963303087 := by
  rw [advance,block213]
  decide +kernel
theorem block215 : advance 215 = 103549419720493473759 := by
  rw [advance,block214]
  decide +kernel
theorem block216 : advance 216 = 103549419736390010158 := by
  rw [advance,block215]
  decide +kernel
theorem block217 : advance 217 = 103549419751102964260 := by
  rw [advance,block216]
  decide +kernel
theorem block218 : advance 218 = 103549419766206950456 := by
  rw [advance,block217]
  decide +kernel
theorem block219 : advance 219 = 103549419780933402760 := by
  rw [advance,block218]
  decide +kernel
theorem block220 : advance 220 = 103549419795206248565 := by
  rw [advance,block219]
  decide +kernel
theorem block221 : advance 221 = 103549419810135278207 := by
  rw [advance,block220]
  decide +kernel
theorem block222 : advance 222 = 103549419824086972177 := by
  rw [advance,block221]
  decide +kernel
theorem block223 : advance 223 = 103549419838622682192 := by
  rw [advance,block222]
  decide +kernel
theorem block224 : advance 224 = 103549419852719087024 := by
  rw [advance,block223]
  decide +kernel

#print axioms prime
#print axioms block224
end PrimeWindows.Brun.Pole.Product
