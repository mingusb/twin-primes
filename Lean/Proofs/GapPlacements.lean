module
public import GapStencils

@[expose] public section


namespace PrimeWindows.Gap.Progression.Mesh
open Finset Classical
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem placed {E G : Exceptions} {M k out : ℕ} (ok : Stencil E M)
    (fits : k ≤ 27) (pass : Safe E k G) (bit : M <<< k = out) : Fixed G out := by
  subst out
  exact move ok fits pass

theorem atRow0 : Fixed [(11,5),(13,1)] 237637988414988477474214 := by
  exact placed (k := 1) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow1 : Fixed [(11,3),(13,12)] 475275976829976954948428 := by
  exact placed (k := 2) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow2 : Fixed [(11,10),(13,8)] 1901103907319907819793712 := by
  exact placed (k := 4) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow3 : Fixed [(11,4),(13,2)] 15208831258559262558349696 := by
  exact placed (k := 7) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow6 : Fixed [(11,3),(13,3)] 973365200547792803734380544 := by
  exact placed (k := 13) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow8 : Fixed [(11,8),(13,10)] 7786921604382342429875044352 := by
  exact placed (k := 16) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow9 : Fixed [(11,2),(13,4)] 62295372835058739439000354816 := by
  exact placed (k := 19) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow10 : Fixed [(11,7),(13,11)] 498362982680469915512002838528 := by
  exact placed (k := 22) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow12 : Fixed [(11,10),(13,3)] 7973807722887518648192045416448 := by
  exact placed (k := 26) shape1 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow14 : Fixed [(11,2),(13,10)] 479998920055069583231564 := by
  exact placed (k := 2) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow15 : Fixed [(11,9),(13,6)] 1919995680220278332926256 := by
  exact placed (k := 4) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow17 : Fixed [(11,1),(13,11)] 30719930883524453326820096 := by
  exact placed (k := 8) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow18 : Fixed [(11,6),(13,5)] 245759447068195626614560768 := by
  exact placed (k := 11) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow19 : Fixed [(11,2),(13,1)] 983037788272782506458243072 := by
  exact placed (k := 13) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow20 : Fixed [(11,0),(13,12)] 1966075576545565012916486144 := by
  exact placed (k := 14) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow22 : Fixed [(11,1),(13,2)] 62914418449458080413327556608 := by
  exact placed (k := 19) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow23 : Fixed [(11,6),(13,9)] 503315347595664643306620452864 := by
  exact placed (k := 22) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow24 : Fixed [(11,4),(13,7)] 1006630695191329286613240905728 := by
  exact placed (k := 23) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow25 : Fixed [(11,9),(13,1)] 8053045561530634292905927245824 := by
  exact placed (k := 26) shape2 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow26 : Fixed [(11,2),(13,8)] 498592653615631279755628 := by
  exact placed (k := 2) shape4 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow27 : Fixed [(11,7),(13,2)] 3988741228925050238045024 := by
  exact placed (k := 5) shape4 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow29 : Fixed [(11,1),(13,9)] 31909929831400401904360192 := by
  exact placed (k := 8) shape4 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow30 : Fixed [(11,8),(13,5)] 127639719325601607617440768 := by
  exact placed (k := 10) shape4 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow32 : Fixed [(11,0),(13,10)] 2042235509209625721879052288 := by
  exact placed (k := 14) shape4 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow35 : Fixed [(11,10),(13,11)] 130703072589416046200259346432 := by
  exact placed (k := 20) shape4 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow36 : Fixed [(11,6),(13,7)] 522812290357664184801037385728 := by
  exact placed (k := 22) shape4 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow38 : Fixed [(11,5),(13,3)] 257540268372971124631958 := by
  exact placed (k := 1) shape5 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow40 : Fixed [(11,4),(13,4)] 16482577175870151976445312 := by
  exact placed (k := 7) shape5 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow42 : Fixed [(11,9),(13,11)] 131860617406961215811562496 := by
  exact placed (k := 10) shape5 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow43 : Fixed [(11,7),(13,9)] 263721234813922431623124992 := by
  exact placed (k := 11) shape5 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow44 : Fixed [(11,3),(13,5)] 1054884939255689726492499968 := by
  exact placed (k := 13) shape5 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow47 : Fixed [(11,7),(13,0)] 540101088898913139964159983616 := by
  exact placed (k := 22) shape5 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow48 : Fixed [(11,1),(13,7)] 4320808711191305119713279868928 := by
  exact placed (k := 25) shape5 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow50 : Fixed [(11,2),(13,8)] 196361198711973986079085 := by
  exact placed (k := 0) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow51 : Fixed [(11,7),(13,2)] 1570889589695791888632680 := by
  exact placed (k := 3) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow52 : Fixed [(11,3),(13,11)] 6283558358783167554530720 := by
  exact placed (k := 5) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow54 : Fixed [(11,8),(13,5)] 50268466870265340436245760 := by
  exact placed (k := 8) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow56 : Fixed [(11,0),(13,10)] 804295469924245446979932160 := by
  exact placed (k := 12) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow57 : Fixed [(11,5),(13,4)] 6434363759393963575839457280 := by
  exact placed (k := 15) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow58 : Fixed [(11,1),(13,0)] 25737455037575854303357829120 := by
  exact placed (k := 17) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow60 : Fixed [(11,6),(13,7)] 205899640300606834426862632960 := by
  exact placed (k := 20) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow63 : Fixed [(11,3),(13,6)] 26355153958477674806638417018880 := by
  exact placed (k := 27) shape7 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow64 : Fixed [(11,4),(13,4)] 785578560755248656966836 := by
  exact placed (k := 2) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow65 : Fixed [(11,2),(13,2)] 1571157121510497313933672 := by
  exact placed (k := 3) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow66 : Fixed [(11,9),(13,11)] 6284628486041989255734688 := by
  exact placed (k := 5) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow69 : Fixed [(11,8),(13,12)] 402216223106687312367020032 := by
  exact placed (k := 11) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow70 : Fixed [(11,6),(13,10)] 804432446213374624734040064 := by
  exact placed (k := 12) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow71 : Fixed [(11,0),(13,4)] 6435459569706996997872320512 := by
  exact placed (k := 15) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow72 : Fixed [(11,7),(13,0)] 25741838278827987991489282048 := by
  exact placed (k := 17) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow73 : Fixed [(11,5),(13,11)] 51483676557655975982978564096 := by
  exact placed (k := 18) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow74 : Fixed [(11,1),(13,7)] 205934706230623903931914256384 := by
  exact placed (k := 20) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow75 : Fixed [(11,6),(13,1)] 1647477649844991231455314051072 := by
  exact placed (k := 23) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow76 : Fixed [(11,0),(13,8)] 13179821198759929851642512408576 := by
  exact placed (k := 26) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow77 : Fixed [(11,9),(13,6)] 26359642397519859703285024817152 := by
  exact placed (k := 27) shape8 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow78 : Fixed [(11,8),(13,8)] 1702792654738279644698984 := by
  exact placed (k := 3) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow79 : Fixed [(11,4),(13,4)] 6811170618953118578795936 := by
  exact placed (k := 5) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow80 : Fixed [(11,2),(13,2)] 13622341237906237157591872 := by
  exact placed (k := 6) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow81 : Fixed [(11,9),(13,11)] 54489364951624948630367488 := by
  exact placed (k := 8) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow82 : Fixed [(11,7),(13,9)] 108978729903249897260734976 := by
  exact placed (k := 9) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow83 : Fixed [(11,3),(13,5)] 435914919612999589042939904 := by
  exact placed (k := 11) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow85 : Fixed [(11,0),(13,4)] 55797109710463947397496307712 := by
  exact placed (k := 18) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow88 : Fixed [(11,10),(13,5)] 3571015021469692633439763693568 := by
  exact placed (k := 24) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow89 : Fixed [(11,6),(13,1)] 14284060085878770533759054774272 := by
  exact placed (k := 26) shape10 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow90 : Fixed [(11,10),(13,3)] 852853300526212404832660 := by
  exact placed (k := 2) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow91 : Fixed [(11,8),(13,1)] 1705706601052424809665320 := by
  exact placed (k := 3) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow93 : Fixed [(11,9),(13,4)] 54582611233677593909290240 := by
  exact placed (k := 8) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow94 : Fixed [(11,7),(13,2)] 109165222467355187818580480 := by
  exact placed (k := 9) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow95 : Fixed [(11,3),(13,11)] 436660889869420751274321920 := by
  exact placed (k := 11) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow96 : Fixed [(11,8),(13,5)] 3493287118955366010194575360 := by
  exact placed (k := 14) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow98 : Fixed [(11,0),(13,10)] 55892593903285856163113205760 := by
  exact placed (k := 18) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow100 : Fixed [(11,1),(13,0)] 1788563004905147397219622584320 := by
  exact placed (k := 23) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow101 : Fixed [(11,10),(13,11)] 3577126009810294794439245168640 := by
  exact placed (k := 24) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow102 : Fixed [(11,4),(13,5)] 28617008078482358355513961349120 := by
  exact placed (k := 27) shape11 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow103 : Fixed [(11,8),(13,1)] 213439809153782556807725 := by
  exact placed (k := 0) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow104 : Fixed [(11,2),(13,8)] 1707518473230260454461800 := by
  exact placed (k := 3) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow107 : Fixed [(11,1),(13,9)] 109281182286736669085555200 := by
  exact placed (k := 9) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow108 : Fixed [(11,8),(13,5)] 437124729146946676342220800 := by
  exact placed (k := 11) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow110 : Fixed [(11,0),(13,10)] 6993995666351146821475532800 := by
  exact placed (k := 15) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow111 : Fixed [(11,5),(13,4)] 55951965330809174571804262400 := by
  exact placed (k := 18) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow112 : Fixed [(11,1),(13,0)] 223807861323236698287217049600 := by
  exact placed (k := 20) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow113 : Fixed [(11,10),(13,11)] 447615722646473396574434099200 := by
  exact placed (k := 21) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow114 : Fixed [(11,6),(13,7)] 1790462890585893586297736396800 := by
  exact placed (k := 23) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow115 : Fixed [(11,4),(13,5)] 3580925781171787172595472793600 := by
  exact placed (k := 24) shape12 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow116 : Fixed [(11,5),(13,3)] 862003178180285711985044 := by
  exact placed (k := 2) shape13 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow119 : Fixed [(11,2),(13,2)] 110336406807076571134085632 := by
  exact placed (k := 9) shape13 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow120 : Fixed [(11,9),(13,11)] 441345627228306284536342528 := by
  exact placed (k := 11) shape13 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow121 : Fixed [(11,7),(13,9)] 882691254456612569072685056 := by
  exact placed (k := 12) shape13 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow122 : Fixed [(11,3),(13,5)] 3530765017826450276290740224 := by
  exact placed (k := 14) shape13 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow123 : Fixed [(11,6),(13,10)] 56492240285223204420651843584 := by
  exact placed (k := 18) shape13 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow124 : Fixed [(11,0),(13,4)] 451937922281785635365214748672 := by
  exact placed (k := 21) shape13 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow126 : Fixed [(11,1),(13,7)] 14462013513017140331686871957504 := by
  exact placed (k := 26) shape13 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow128 : Fixed [(11,5),(13,1)] 237637988414988477474214 := by
  exact placed (k := 0) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow129 : Fixed [(11,3),(13,12)] 475275976829976954948428 := by
  exact placed (k := 1) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow130 : Fixed [(11,10),(13,8)] 1901103907319907819793712 := by
  exact placed (k := 3) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow131 : Fixed [(11,4),(13,2)] 15208831258559262558349696 := by
  exact placed (k := 6) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow132 : Fixed [(11,2),(13,0)] 30417662517118525116699392 := by
  exact placed (k := 7) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow133 : Fixed [(11,7),(13,7)] 243341300136948200933595136 := by
  exact placed (k := 10) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow134 : Fixed [(11,3),(13,3)] 973365200547792803734380544 := by
  exact placed (k := 12) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow137 : Fixed [(11,2),(13,4)] 62295372835058739439000354816 := by
  exact placed (k := 18) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow138 : Fixed [(11,7),(13,11)] 498362982680469915512002838528 := by
  exact placed (k := 21) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow141 : Fixed [(11,6),(13,12)] 31895230891550074592768181665792 := by
  exact placed (k := 27) shape14 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow143 : Fixed [(11,2),(13,10)] 479998920055069583231564 := by
  exact placed (k := 1) shape15 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow144 : Fixed [(11,9),(13,6)] 1919995680220278332926256 := by
  exact placed (k := 3) shape15 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow146 : Fixed [(11,1),(13,11)] 30719930883524453326820096 := by
  exact placed (k := 7) shape15 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow149 : Fixed [(11,0),(13,12)] 1966075576545565012916486144 := by
  exact placed (k := 13) shape15 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow152 : Fixed [(11,6),(13,9)] 503315347595664643306620452864 := by
  exact placed (k := 21) shape15 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow153 : Fixed [(11,4),(13,7)] 1006630695191329286613240905728 := by
  exact placed (k := 22) shape15 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow154 : Fixed [(11,9),(13,1)] 8053045561530634292905927245824 := by
  exact placed (k := 25) shape15 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow155 : Fixed [(11,5),(13,10)] 32212182246122537171623708983296 := by
  exact placed (k := 27) shape15 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow156 : Fixed [(11,2),(13,8)] 498592653615631279755628 := by
  exact placed (k := 1) shape16 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow157 : Fixed [(11,7),(13,2)] 3988741228925050238045024 := by
  exact placed (k := 4) shape16 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow164 : Fixed [(11,1),(13,0)] 65351536294708023100129673216 := by
  exact placed (k := 18) shape16 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow166 : Fixed [(11,6),(13,7)] 522812290357664184801037385728 := by
  exact placed (k := 21) shape16 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow169 : Fixed [(11,5),(13,3)] 257540268372971124631958 := by
  exact placed (k := 0) shape17 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow170 : Fixed [(11,8),(13,8)] 4120644293967537994111328 := by
  exact placed (k := 4) shape17 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow171 : Fixed [(11,4),(13,4)] 16482577175870151976445312 := by
  exact placed (k := 6) shape17 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow172 : Fixed [(11,2),(13,2)] 32965154351740303952890624 := by
  exact placed (k := 7) shape17 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow176 : Fixed [(11,6),(13,10)] 16878159028091035623879999488 := by
  exact placed (k := 16) shape17 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow180 : Fixed [(11,10),(13,5)] 8641617422382610239426559737856 := by
  exact placed (k := 25) shape17 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow181 : Fixed [(11,6),(13,1)] 34566469689530440957706238951424 := by
  exact placed (k := 27) shape17 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow182 : Fixed [(11,5),(13,11),(17,13)] 2916408552383494858512736 := by
  exact placed (k := 5) shape0 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow183 : Fixed [(11,8),(13,7),(17,0)] 95564875444502359523745333248 := by
  exact placed (k := 20) shape0 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow184 : Fixed [(11,0),(13,2),(17,9)] 127630553626583241315673088 := by
  exact placed (k := 10) shape3 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow185 : Fixed [(11,5),(13,5),(17,8)] 498556850103840786389348 := by
  exact placed (k := 2) shape3 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow186 : Fixed [(11,8),(13,7),(17,1)] 6433192615954979731008552960 := by
  exact placed (k := 15) shape6 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)

theorem atRow187 : Fixed [(11,0),(13,2),(17,8)] 3222480651840033928563474432 := by
  exact placed (k := 14) shape9 (by decide) (by unfold Safe; decide +kernel) (by decide +kernel)
end
end PrimeWindows.Gap.Progression.Mesh
