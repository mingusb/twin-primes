module
public import GapMesh
public import GapPlacements

@[expose] public section


namespace PrimeWindows.Gap.Progression.Mesh
open Finset Classical
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem bundle0 : Breaks [(11,2),(11,4),(11,6),(11,3),(11,7),(11,9),(13,0),(13,2),(13,4),(13,6),(13,8),(13,12),(13,1),(13,7)] := by
  apply force [13622341237906237157591872,8053045561530634292905927245824,785578560755248656966836,1919995680220278332926256,1790462890585893586297736396800,34566469689530440957706238951424,498592653615631279755628,26355153958477674806638417018880,475275976829976954948428,25741838278827987991489282048,15208831258559262558349696,1571157121510497313933672,1647477649844991231455314051072,1006630695191329286613240905728]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow80 (by decide +kernel)
    · exact fits_guard atRow154 (by decide +kernel)
    · exact fits_guard atRow64 (by decide +kernel)
    · exact fits_guard atRow144 (by decide +kernel)
    · exact fits_guard atRow114 (by decide +kernel)
    · exact fits_guard atRow181 (by decide +kernel)
    · exact fits_guard atRow26 (by decide +kernel)
    · exact fits_guard atRow63 (by decide +kernel)
    · exact fits_guard atRow1 (by decide +kernel)
    · exact fits_guard atRow72 (by decide +kernel)
    · exact fits_guard atRow131 (by decide +kernel)
    · exact fits_guard atRow65 (by decide +kernel)
    · exact fits_guard atRow75 (by decide +kernel)
    · exact fits_guard atRow24 (by decide +kernel)
  · decide +kernel

theorem bundle1 : Breaks [(11,0),(11,8),(11,10),(11,1),(11,5),(13,0),(13,8),(13,10),(13,1),(13,3),(13,5),(13,7),(13,11),(17,0),(17,8)] := by
  apply force [30719930883524453326820096,14462013513017140331686871957504,257540268372971124631958,51483676557655975982978564096,1702792654738279644698984,223807861323236698287217049600,13179821198759929851642512408576,50268466870265340436245760,447615722646473396574434099200,32212182246122537171623708983296,55892593903285856163113205760,213439809153782556807725,498556850103840786389348,95564875444502359523745333248]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow146 (by decide +kernel)
    · exact fits_guard atRow126 (by decide +kernel)
    · exact fits_guard atRow169 (by decide +kernel)
    · exact fits_guard atRow73 (by decide +kernel)
    · exact fits_guard atRow78 (by decide +kernel)
    · exact fits_guard atRow112 (by decide +kernel)
    · exact fits_guard atRow76 (by decide +kernel)
    · exact fits_guard atRow54 (by decide +kernel)
    · exact fits_guard atRow113 (by decide +kernel)
    · exact fits_guard atRow155 (by decide +kernel)
    · exact fits_guard atRow98 (by decide +kernel)
    · exact fits_guard atRow103 (by decide +kernel)
    · exact fits_guard atRow185 (by decide +kernel)
    · exact fits_guard atRow183 (by decide +kernel)
  · decide +kernel

theorem bundle2 : Breaks [(11,2),(11,6),(11,1),(11,3),(11,5),(11,7),(11,9),(13,2),(13,12),(13,1),(13,3),(13,7),(13,9),(13,11)] := by
  apply force [109281182286736669085555200,62914418449458080413327556608,6283558358783167554530720,1570889589695791888632680,31895230891550074592768181665792,498362982680469915512002838528,34566469689530440957706238951424,475275976829976954948428,51483676557655975982978564096,205899640300606834426862632960,441345627228306284536342528,1571157121510497313933672,4320808711191305119713279868928,973365200547792803734380544,8053045561530634292905927245824]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow107 (by decide +kernel)
    · exact fits_guard atRow22 (by decide +kernel)
    · exact fits_guard atRow52 (by decide +kernel)
    · exact fits_guard atRow51 (by decide +kernel)
    · exact fits_guard atRow141 (by decide +kernel)
    · exact fits_guard atRow10 (by decide +kernel)
    · exact fits_guard atRow181 (by decide +kernel)
    · exact fits_guard atRow1 (by decide +kernel)
    · exact fits_guard atRow73 (by decide +kernel)
    · exact fits_guard atRow60 (by decide +kernel)
    · exact fits_guard atRow120 (by decide +kernel)
    · exact fits_guard atRow65 (by decide +kernel)
    · exact fits_guard atRow48 (by decide +kernel)
    · exact fits_guard atRow134 (by decide +kernel)
    · exact fits_guard atRow25 (by decide +kernel)
  · decide +kernel

theorem bundle3 : Breaks [(11,0),(11,2),(11,4),(11,8),(11,1),(11,9),(13,0),(13,2),(13,4),(13,6),(13,8),(13,10),(13,12),(13,7),(17,8)] := by
  apply force [6435459569706996997872320512,785578560755248656966836,1571157121510497313933672,26359642397519859703285024817152,13179821198759929851642512408576,205934706230623903931914256384,498592653615631279755628,479998920055069583231564,402216223106687312367020032,223807861323236698287217049600,30417662517118525116699392,3222480651840033928563474432,14462013513017140331686871957504,55892593903285856163113205760,1006630695191329286613240905728,1788563004905147397219622584320]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow71 (by decide +kernel)
    · exact fits_guard atRow64 (by decide +kernel)
    · exact fits_guard atRow65 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow76 (by decide +kernel)
    · exact fits_guard atRow74 (by decide +kernel)
    · exact fits_guard atRow156 (by decide +kernel)
    · exact fits_guard atRow14 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow112 (by decide +kernel)
    · exact fits_guard atRow132 (by decide +kernel)
    · exact fits_guard atRow187 (by decide +kernel)
    · exact fits_guard atRow126 (by decide +kernel)
    · exact fits_guard atRow98 (by decide +kernel)
    · exact fits_guard atRow153 (by decide +kernel)
    · exact fits_guard atRow100 (by decide +kernel)
  · decide +kernel

theorem bundle4 : Breaks [(11,0),(11,2),(11,4),(11,10),(11,3),(11,7),(13,0),(13,2),(13,4),(13,6),(13,10),(13,3),(13,9),(13,11),(17,9)] := by
  apply force [882691254456612569072685056,6283558358783167554530720,26355153958477674806638417018880,3577126009810294794439245168640,451937922281785635365214748672,852853300526212404832660,6811170618953118578795936,498362982680469915512002838528,55892593903285856163113205760,109165222467355187818580480,62295372835058739439000354816,127630553626583241315673088,25741838278827987991489282048,6435459569706996997872320512,479998920055069583231564]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow121 (by decide +kernel)
    · exact fits_guard atRow52 (by decide +kernel)
    · exact fits_guard atRow63 (by decide +kernel)
    · exact fits_guard atRow101 (by decide +kernel)
    · exact fits_guard atRow124 (by decide +kernel)
    · exact fits_guard atRow90 (by decide +kernel)
    · exact fits_guard atRow79 (by decide +kernel)
    · exact fits_guard atRow138 (by decide +kernel)
    · exact fits_guard atRow98 (by decide +kernel)
    · exact fits_guard atRow94 (by decide +kernel)
    · exact fits_guard atRow137 (by decide +kernel)
    · exact fits_guard atRow184 (by decide +kernel)
    · exact fits_guard atRow72 (by decide +kernel)
    · exact fits_guard atRow71 (by decide +kernel)
    · exact fits_guard atRow143 (by decide +kernel)
  · decide +kernel

theorem bundle5 : Breaks [(11,0),(11,4),(11,6),(11,8),(11,10),(11,3),(11,7),(13,0),(13,2),(13,10),(13,12),(13,1),(13,5),(13,9),(13,11)] := by
  apply force [3571015021469692633439763693568,31895230891550074592768181665792,1705706601052424809665320,1966075576545565012916486144,503315347595664643306620452864,475275976829976954948428,6283558358783167554530720,14284060085878770533759054774272,402216223106687312367020032,55892593903285856163113205760,130703072589416046200259346432,15208831258559262558349696,436660889869420751274321920,3988741228925050238045024,25741838278827987991489282048]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow88 (by decide +kernel)
    · exact fits_guard atRow141 (by decide +kernel)
    · exact fits_guard atRow91 (by decide +kernel)
    · exact fits_guard atRow20 (by decide +kernel)
    · exact fits_guard atRow23 (by decide +kernel)
    · exact fits_guard atRow129 (by decide +kernel)
    · exact fits_guard atRow52 (by decide +kernel)
    · exact fits_guard atRow89 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow98 (by decide +kernel)
    · exact fits_guard atRow35 (by decide +kernel)
    · exact fits_guard atRow131 (by decide +kernel)
    · exact fits_guard atRow95 (by decide +kernel)
    · exact fits_guard atRow157 (by decide +kernel)
    · exact fits_guard atRow72 (by decide +kernel)
  · decide +kernel

theorem bundle6 : Breaks [(11,0),(11,4),(11,6),(11,8),(11,10),(11,1),(11,5),(11,7),(13,2),(13,12),(13,1),(13,3),(13,5),(13,7),(13,9)] := by
  apply force [127639719325601607617440768,8641617422382610239426559737856,31895230891550074592768181665792,1705706601052424809665320,257540268372971124631958,1966075576545565012916486144,237637988414988477474214,503315347595664643306620452864,4320808711191305119713279868928,14284060085878770533759054774272,402216223106687312367020032,3988741228925050238045024,108978729903249897260734976,15208831258559262558349696,522812290357664184801037385728,1006630695191329286613240905728]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow30 (by decide +kernel)
    · exact fits_guard atRow180 (by decide +kernel)
    · exact fits_guard atRow141 (by decide +kernel)
    · exact fits_guard atRow91 (by decide +kernel)
    · exact fits_guard atRow38 (by decide +kernel)
    · exact fits_guard atRow149 (by decide +kernel)
    · exact fits_guard atRow0 (by decide +kernel)
    · exact fits_guard atRow152 (by decide +kernel)
    · exact fits_guard atRow48 (by decide +kernel)
    · exact fits_guard atRow89 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow27 (by decide +kernel)
    · exact fits_guard atRow82 (by decide +kernel)
    · exact fits_guard atRow3 (by decide +kernel)
    · exact fits_guard atRow36 (by decide +kernel)
    · exact fits_guard atRow153 (by decide +kernel)
  · decide +kernel

theorem bundle7 : Breaks [(11,4),(11,6),(11,8),(11,10),(11,3),(11,5),(11,9),(13,4),(13,6),(13,10),(13,12),(13,3),(13,5),(13,7),(13,9),(13,11),(17,1),(17,13)] := by
  apply force [1919995680220278332926256,26355153958477674806638417018880,6434363759393963575839457280,503315347595664643306620452864,973365200547792803734380544,447615722646473396574434099200,1790462890585893586297736396800,475275976829976954948428,54489364951624948630367488,1054884939255689726492499968,26359642397519859703285024817152,402216223106687312367020032,6433192615954979731008552960,28617008078482358355513961349120,2916408552383494858512736,56492240285223204420651843584,127639719325601607617440768]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow15 (by decide +kernel)
    · exact fits_guard atRow63 (by decide +kernel)
    · exact fits_guard atRow57 (by decide +kernel)
    · exact fits_guard atRow152 (by decide +kernel)
    · exact fits_guard atRow6 (by decide +kernel)
    · exact fits_guard atRow113 (by decide +kernel)
    · exact fits_guard atRow114 (by decide +kernel)
    · exact fits_guard atRow1 (by decide +kernel)
    · exact fits_guard atRow81 (by decide +kernel)
    · exact fits_guard atRow44 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow186 (by decide +kernel)
    · exact fits_guard atRow102 (by decide +kernel)
    · exact fits_guard atRow182 (by decide +kernel)
    · exact fits_guard atRow123 (by decide +kernel)
    · exact fits_guard atRow30 (by decide +kernel)
  · decide +kernel

theorem bundle8 : Breaks [(11,0),(11,2),(11,8),(11,1),(11,3),(11,5),(11,9),(13,0),(13,2),(13,6),(13,8),(13,12),(13,1),(13,3),(13,9),(13,11)] := by
  apply force [109281182286736669085555200,13179821198759929851642512408576,26359642397519859703285024817152,237637988414988477474214,65351536294708023100129673216,1705706601052424809665320,1571157121510497313933672,213439809153782556807725,131860617406961215811562496,257540268372971124631958,402216223106687312367020032,30719930883524453326820096,983037788272782506458243072,32965154351740303952890624,436660889869420751274321920]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow107 (by decide +kernel)
    · exact fits_guard atRow76 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow128 (by decide +kernel)
    · exact fits_guard atRow164 (by decide +kernel)
    · exact fits_guard atRow91 (by decide +kernel)
    · exact fits_guard atRow65 (by decide +kernel)
    · exact fits_guard atRow103 (by decide +kernel)
    · exact fits_guard atRow42 (by decide +kernel)
    · exact fits_guard atRow169 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow17 (by decide +kernel)
    · exact fits_guard atRow19 (by decide +kernel)
    · exact fits_guard atRow172 (by decide +kernel)
    · exact fits_guard atRow95 (by decide +kernel)
  · decide +kernel

theorem bundle9 : Breaks [(11,0),(11,2),(11,8),(11,1),(11,3),(11,9),(13,2),(13,4),(13,6),(13,8),(13,10),(13,1),(13,5),(13,7),(13,9),(17,1),(17,9)] := by
  apply force [54582611233677593909290240,26359642397519859703285024817152,498592653615631279755628,3530765017826450276290740224,14462013513017140331686871957504,13179821198759929851642512408576,1919995680220278332926256,31909929831400401904360192,479998920055069583231564,1705706601052424809665320,55892593903285856163113205760,62295372835058739439000354816,127630553626583241315673088,1571157121510497313933672,6433192615954979731008552960]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow93 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow156 (by decide +kernel)
    · exact fits_guard atRow122 (by decide +kernel)
    · exact fits_guard atRow126 (by decide +kernel)
    · exact fits_guard atRow76 (by decide +kernel)
    · exact fits_guard atRow15 (by decide +kernel)
    · exact fits_guard atRow29 (by decide +kernel)
    · exact fits_guard atRow143 (by decide +kernel)
    · exact fits_guard atRow91 (by decide +kernel)
    · exact fits_guard atRow98 (by decide +kernel)
    · exact fits_guard atRow9 (by decide +kernel)
    · exact fits_guard atRow184 (by decide +kernel)
    · exact fits_guard atRow65 (by decide +kernel)
    · exact fits_guard atRow186 (by decide +kernel)
  · decide +kernel

theorem bundle10 : Breaks [(11,4),(11,6),(11,8),(11,10),(11,1),(11,5),(11,7),(11,9),(13,0),(13,2),(13,4),(13,6),(13,8),(13,10),(13,1),(13,11),(17,13)] := by
  apply force [30719930883524453326820096,498362982680469915512002838528,1919995680220278332926256,55951965330809174571804262400,32212182246122537171623708983296,1702792654738279644698984,447615722646473396574434099200,25741838278827987991489282048,213439809153782556807725,15208831258559262558349696,1570889589695791888632680,54489364951624948630367488,8053045561530634292905927245824,16878159028091035623879999488,2916408552383494858512736,540101088898913139964159983616]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow146 (by decide +kernel)
    · exact fits_guard atRow138 (by decide +kernel)
    · exact fits_guard atRow15 (by decide +kernel)
    · exact fits_guard atRow111 (by decide +kernel)
    · exact fits_guard atRow155 (by decide +kernel)
    · exact fits_guard atRow78 (by decide +kernel)
    · exact fits_guard atRow113 (by decide +kernel)
    · exact fits_guard atRow72 (by decide +kernel)
    · exact fits_guard atRow103 (by decide +kernel)
    · exact fits_guard atRow3 (by decide +kernel)
    · exact fits_guard atRow51 (by decide +kernel)
    · exact fits_guard atRow81 (by decide +kernel)
    · exact fits_guard atRow25 (by decide +kernel)
    · exact fits_guard atRow176 (by decide +kernel)
    · exact fits_guard atRow182 (by decide +kernel)
    · exact fits_guard atRow47 (by decide +kernel)
  · decide +kernel

theorem bundle11 : Breaks [(11,2),(11,6),(11,8),(11,10),(11,1),(11,3),(11,7),(13,0),(13,6),(13,8),(13,10),(13,3),(13,5),(13,7),(13,9),(13,11)] := by
  apply force [479998920055069583231564,4320808711191305119713279868928,65351536294708023100129673216,3577126009810294794439245168640,196361198711973986079085,26355153958477674806638417018880,435914919612999589042939904,804432446213374624734040064,973365200547792803734380544,436660889869420751274321920,245759447068195626614560768,4120644293967537994111328,437124729146946676342220800,263721234813922431623124992,1901103907319907819793712,30719930883524453326820096,852853300526212404832660]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow14 (by decide +kernel)
    · exact fits_guard atRow48 (by decide +kernel)
    · exact fits_guard atRow164 (by decide +kernel)
    · exact fits_guard atRow101 (by decide +kernel)
    · exact fits_guard atRow50 (by decide +kernel)
    · exact fits_guard atRow63 (by decide +kernel)
    · exact fits_guard atRow83 (by decide +kernel)
    · exact fits_guard atRow70 (by decide +kernel)
    · exact fits_guard atRow134 (by decide +kernel)
    · exact fits_guard atRow95 (by decide +kernel)
    · exact fits_guard atRow18 (by decide +kernel)
    · exact fits_guard atRow170 (by decide +kernel)
    · exact fits_guard atRow108 (by decide +kernel)
    · exact fits_guard atRow43 (by decide +kernel)
    · exact fits_guard atRow2 (by decide +kernel)
    · exact fits_guard atRow146 (by decide +kernel)
    · exact fits_guard atRow90 (by decide +kernel)
  · decide +kernel

theorem bundle12 : Breaks [(11,0),(11,2),(11,4),(11,6),(11,1),(11,5),(11,7),(11,9),(13,0),(13,4),(13,6),(13,8),(13,10),(13,12),(13,1),(13,3),(13,5),(13,7),(13,11),(17,13)] := by
  apply force [55797109710463947397496307712,257540268372971124631958,32212182246122537171623708983296,30417662517118525116699392,1919995680220278332926256,6284628486041989255734688,26359642397519859703285024817152,3580925781171787172595472793600,785578560755248656966836,51483676557655975982978564096,25737455037575854303357829120,205934706230623903931914256384,498592653615631279755628,1647477649844991231455314051072,55892593903285856163113205760,498362982680469915512002838528,62295372835058739439000354816,2916408552383494858512736,1966075576545565012916486144]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow85 (by decide +kernel)
    · exact fits_guard atRow38 (by decide +kernel)
    · exact fits_guard atRow155 (by decide +kernel)
    · exact fits_guard atRow132 (by decide +kernel)
    · exact fits_guard atRow15 (by decide +kernel)
    · exact fits_guard atRow66 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow115 (by decide +kernel)
    · exact fits_guard atRow64 (by decide +kernel)
    · exact fits_guard atRow73 (by decide +kernel)
    · exact fits_guard atRow58 (by decide +kernel)
    · exact fits_guard atRow74 (by decide +kernel)
    · exact fits_guard atRow156 (by decide +kernel)
    · exact fits_guard atRow75 (by decide +kernel)
    · exact fits_guard atRow98 (by decide +kernel)
    · exact fits_guard atRow10 (by decide +kernel)
    · exact fits_guard atRow9 (by decide +kernel)
    · exact fits_guard atRow182 (by decide +kernel)
    · exact fits_guard atRow20 (by decide +kernel)
  · decide +kernel

theorem bundle13 : Breaks [(11,0),(11,2),(11,8),(11,10),(11,1),(11,3),(11,5),(13,0),(13,2),(13,8),(13,10),(13,12),(13,1),(13,7),(13,11)] := by
  apply force [13179821198759929851642512408576,1901103907319907819793712,475275976829976954948428,447615722646473396574434099200,32212182246122537171623708983296,436660889869420751274321920,1705706601052424809665320,4120644293967537994111328,13622341237906237157591872,55892593903285856163113205760,51483676557655975982978564096,65351536294708023100129673216,14462013513017140331686871957504,1571157121510497313933672,213439809153782556807725]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow76 (by decide +kernel)
    · exact fits_guard atRow2 (by decide +kernel)
    · exact fits_guard atRow129 (by decide +kernel)
    · exact fits_guard atRow113 (by decide +kernel)
    · exact fits_guard atRow155 (by decide +kernel)
    · exact fits_guard atRow95 (by decide +kernel)
    · exact fits_guard atRow91 (by decide +kernel)
    · exact fits_guard atRow170 (by decide +kernel)
    · exact fits_guard atRow80 (by decide +kernel)
    · exact fits_guard atRow98 (by decide +kernel)
    · exact fits_guard atRow73 (by decide +kernel)
    · exact fits_guard atRow164 (by decide +kernel)
    · exact fits_guard atRow126 (by decide +kernel)
    · exact fits_guard atRow65 (by decide +kernel)
    · exact fits_guard atRow103 (by decide +kernel)
  · decide +kernel

theorem bundle14 : Breaks [(11,0),(11,2),(11,4),(11,10),(11,5),(11,7),(11,9),(13,2),(13,4),(13,6),(13,10),(13,3),(13,9),(13,11),(17,8)] := by
  apply force [1919995680220278332926256,451937922281785635365214748672,804295469924245446979932160,498362982680469915512002838528,785578560755248656966836,109165222467355187818580480,32212182246122537171623708983296,6284628486041989255734688,447615722646473396574434099200,263721234813922431623124992,257540268372971124631958,6811170618953118578795936,26359642397519859703285024817152,3222480651840033928563474432,852853300526212404832660,7973807722887518648192045416448,110336406807076571134085632]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow15 (by decide +kernel)
    · exact fits_guard atRow124 (by decide +kernel)
    · exact fits_guard atRow56 (by decide +kernel)
    · exact fits_guard atRow10 (by decide +kernel)
    · exact fits_guard atRow64 (by decide +kernel)
    · exact fits_guard atRow94 (by decide +kernel)
    · exact fits_guard atRow155 (by decide +kernel)
    · exact fits_guard atRow66 (by decide +kernel)
    · exact fits_guard atRow113 (by decide +kernel)
    · exact fits_guard atRow43 (by decide +kernel)
    · exact fits_guard atRow169 (by decide +kernel)
    · exact fits_guard atRow79 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow187 (by decide +kernel)
    · exact fits_guard atRow90 (by decide +kernel)
    · exact fits_guard atRow12 (by decide +kernel)
    · exact fits_guard atRow119 (by decide +kernel)
  · decide +kernel

theorem bundle15 : Breaks [(11,0),(11,2),(11,8),(11,1),(11,3),(11,9),(13,2),(13,6),(13,8),(13,10),(13,1),(13,3),(13,5),(13,7),(13,9),(17,0),(17,8)] := by
  apply force [26359642397519859703285024817152,1919995680220278332926256,13179821198759929851642512408576,973365200547792803734380544,196361198711973986079085,14462013513017140331686871957504,3530765017826450276290740224,479998920055069583231564,1705706601052424809665320,31909929831400401904360192,3493287118955366010194575360,3222480651840033928563474432,55892593903285856163113205760,1571157121510497313933672,95564875444502359523745333248]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow15 (by decide +kernel)
    · exact fits_guard atRow76 (by decide +kernel)
    · exact fits_guard atRow134 (by decide +kernel)
    · exact fits_guard atRow50 (by decide +kernel)
    · exact fits_guard atRow126 (by decide +kernel)
    · exact fits_guard atRow122 (by decide +kernel)
    · exact fits_guard atRow143 (by decide +kernel)
    · exact fits_guard atRow91 (by decide +kernel)
    · exact fits_guard atRow29 (by decide +kernel)
    · exact fits_guard atRow96 (by decide +kernel)
    · exact fits_guard atRow187 (by decide +kernel)
    · exact fits_guard atRow98 (by decide +kernel)
    · exact fits_guard atRow65 (by decide +kernel)
    · exact fits_guard atRow183 (by decide +kernel)
  · decide +kernel

theorem bundle16 : Breaks [(11,0),(11,4),(11,8),(11,10),(11,1),(11,5),(11,9),(13,0),(13,4),(13,6),(13,10),(13,12),(13,3),(13,5),(13,7),(13,11),(17,0)] := by
  apply force [257540268372971124631958,51483676557655975982978564096,3580925781171787172595472793600,785578560755248656966836,402216223106687312367020032,50268466870265340436245760,32212182246122537171623708983296,3577126009810294794439245168640,223807861323236698287217049600,4320808711191305119713279868928,16482577175870151976445312,95564875444502359523745333248,26359642397519859703285024817152,852853300526212404832660,6993995666351146821475532800]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow38 (by decide +kernel)
    · exact fits_guard atRow73 (by decide +kernel)
    · exact fits_guard atRow115 (by decide +kernel)
    · exact fits_guard atRow64 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow54 (by decide +kernel)
    · exact fits_guard atRow155 (by decide +kernel)
    · exact fits_guard atRow101 (by decide +kernel)
    · exact fits_guard atRow112 (by decide +kernel)
    · exact fits_guard atRow48 (by decide +kernel)
    · exact fits_guard atRow40 (by decide +kernel)
    · exact fits_guard atRow183 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow90 (by decide +kernel)
    · exact fits_guard atRow110 (by decide +kernel)
  · decide +kernel

theorem bundle17 : Breaks [(11,0),(11,4),(11,6),(11,8),(11,5),(11,7),(11,9),(13,0),(13,4),(13,6),(13,8),(13,10),(13,12),(13,3),(13,5),(13,7),(13,11),(17,8)] := by
  apply force [1919995680220278332926256,32212182246122537171623708983296,498362982680469915512002838528,785578560755248656966836,51483676557655975982978564096,1702792654738279644698984,26359642397519859703285024817152,25741838278827987991489282048,451937922281785635365214748672,16482577175870151976445312,2042235509209625721879052288,13179821198759929851642512408576,402216223106687312367020032,257540268372971124631958,437124729146946676342220800,522812290357664184801037385728,498556850103840786389348]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow15 (by decide +kernel)
    · exact fits_guard atRow155 (by decide +kernel)
    · exact fits_guard atRow138 (by decide +kernel)
    · exact fits_guard atRow64 (by decide +kernel)
    · exact fits_guard atRow73 (by decide +kernel)
    · exact fits_guard atRow78 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow72 (by decide +kernel)
    · exact fits_guard atRow124 (by decide +kernel)
    · exact fits_guard atRow171 (by decide +kernel)
    · exact fits_guard atRow32 (by decide +kernel)
    · exact fits_guard atRow76 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow38 (by decide +kernel)
    · exact fits_guard atRow108 (by decide +kernel)
    · exact fits_guard atRow166 (by decide +kernel)
    · exact fits_guard atRow185 (by decide +kernel)
  · decide +kernel

theorem bundle18 : Breaks [(11,0),(11,4),(11,8),(11,10),(11,1),(11,3),(11,5),(11,7),(11,9),(13,0),(13,4),(13,6),(13,8),(13,12),(13,3),(13,7),(13,11),(17,1)] := by
  apply force [51483676557655975982978564096,6284628486041989255734688,475275976829976954948428,26355153958477674806638417018880,1919995680220278332926256,6811170618953118578795936,25737455037575854303357829120,13179821198759929851642512408576,205934706230623903931914256384,402216223106687312367020032,6433192615954979731008552960,243341300136948200933595136,973365200547792803734380544,1006630695191329286613240905728,14462013513017140331686871957504,852853300526212404832660]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow73 (by decide +kernel)
    · exact fits_guard atRow66 (by decide +kernel)
    · exact fits_guard atRow1 (by decide +kernel)
    · exact fits_guard atRow63 (by decide +kernel)
    · exact fits_guard atRow15 (by decide +kernel)
    · exact fits_guard atRow79 (by decide +kernel)
    · exact fits_guard atRow58 (by decide +kernel)
    · exact fits_guard atRow76 (by decide +kernel)
    · exact fits_guard atRow74 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow186 (by decide +kernel)
    · exact fits_guard atRow133 (by decide +kernel)
    · exact fits_guard atRow6 (by decide +kernel)
    · exact fits_guard atRow153 (by decide +kernel)
    · exact fits_guard atRow126 (by decide +kernel)
    · exact fits_guard atRow90 (by decide +kernel)
  · decide +kernel

theorem bundle19 : Breaks [(11,2),(11,4),(11,6),(11,8),(11,3),(11,5),(11,7),(11,9),(13,2),(13,4),(13,6),(13,8),(13,10),(13,12),(13,3),(13,5),(13,9),(13,11)] := by
  apply force [882691254456612569072685056,31895230891550074592768181665792,6283558358783167554530720,51483676557655975982978564096,862003178180285711985044,1707518473230260454461800,26359642397519859703285024817152,6811170618953118578795936,62295372835058739439000354816,1571157121510497313933672,245759447068195626614560768,109165222467355187818580480,28617008078482358355513961349120,402216223106687312367020032,436660889869420751274321920,973365200547792803734380544,7786921604382342429875044352]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow121 (by decide +kernel)
    · exact fits_guard atRow141 (by decide +kernel)
    · exact fits_guard atRow52 (by decide +kernel)
    · exact fits_guard atRow73 (by decide +kernel)
    · exact fits_guard atRow116 (by decide +kernel)
    · exact fits_guard atRow104 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
    · exact fits_guard atRow79 (by decide +kernel)
    · exact fits_guard atRow137 (by decide +kernel)
    · exact fits_guard atRow65 (by decide +kernel)
    · exact fits_guard atRow18 (by decide +kernel)
    · exact fits_guard atRow94 (by decide +kernel)
    · exact fits_guard atRow102 (by decide +kernel)
    · exact fits_guard atRow69 (by decide +kernel)
    · exact fits_guard atRow95 (by decide +kernel)
    · exact fits_guard atRow134 (by decide +kernel)
    · exact fits_guard atRow8 (by decide +kernel)
  · decide +kernel

theorem bundle20 : Breaks [(11,0),(11,2),(11,4),(11,6),(11,10),(11,1),(11,3),(11,7),(11,9),(13,0),(13,4),(13,6),(13,8),(13,12),(13,1),(13,3),(13,7),(13,11)] := by
  apply force [475275976829976954948428,34566469689530440957706238951424,8053045561530634292905927245824,205899640300606834426862632960,6283558358783167554530720,1966075576545565012916486144,1901103907319907819793712,785578560755248656966836,25741838278827987991489282048,498362982680469915512002838528,26355153958477674806638417018880,243341300136948200933595136,852853300526212404832660,30719930883524453326820096,62295372835058739439000354816,26359642397519859703285024817152]
  · intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_guard atRow1 (by decide +kernel)
    · exact fits_guard atRow181 (by decide +kernel)
    · exact fits_guard atRow154 (by decide +kernel)
    · exact fits_guard atRow60 (by decide +kernel)
    · exact fits_guard atRow52 (by decide +kernel)
    · exact fits_guard atRow20 (by decide +kernel)
    · exact fits_guard atRow130 (by decide +kernel)
    · exact fits_guard atRow64 (by decide +kernel)
    · exact fits_guard atRow72 (by decide +kernel)
    · exact fits_guard atRow10 (by decide +kernel)
    · exact fits_guard atRow63 (by decide +kernel)
    · exact fits_guard atRow133 (by decide +kernel)
    · exact fits_guard atRow90 (by decide +kernel)
    · exact fits_guard atRow146 (by decide +kernel)
    · exact fits_guard atRow9 (by decide +kernel)
    · exact fits_guard atRow77 (by decide +kernel)
  · decide +kernel
end
end PrimeWindows.Gap.Progression.Mesh
