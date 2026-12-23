module
public import DirectPart0
public import DirectPart1
public import DirectPart2
public import DirectPart3

@[expose] public section

open PrimeWindows.checks
namespace Table19

theorem endpointJoin {s t : Book} {a b c d : Nat}
    (h : direct s = (a,b)) (k : direct t = (c,d)) :
    direct (.join s t) = (a+c,b+d) := by rw [direct,h,k]

theorem endpointFull0LLR : direct dFull0LLR = (1056001128663204064687049247,0) := endpointJoin endpointS0G0001 endpointS0G0002
theorem endpointFull0LL : direct dFull0LL = (2005291242131691411237423788,0) := endpointJoin endpointS0G0000 endpointFull0LLR
theorem endpointFull0LRR : direct dFull0LRR = (528216888401905584502986169,0) := endpointJoin endpointS0G0004 endpointS0G0005
theorem endpointFull0LR : direct dFull0LR = (884320440829590348415316700,0) := endpointJoin endpointS0G0003 endpointFull0LRR
theorem endpointFull0L : direct dFull0L = (2889611682961281759652740488,0) := endpointJoin endpointFull0LL endpointFull0LR
theorem endpointFull0RLR : direct dFull0RLR = (349279413247755029908788867,0) := endpointJoin endpointS0G0007 endpointS0G0008
theorem endpointFull0RL : direct dFull0RL = (546155980951250016628380824,0) := endpointJoin endpointS0G0006 endpointFull0RLR
theorem endpointFull0RRR : direct dFull0RRR = (164053568256642505688750980,0) := endpointJoin endpointS0G0010 endpointS0G0011
theorem endpointFull0RR : direct dFull0RR = (312023813779903100241338502,0) := endpointJoin endpointS0G0009 endpointFull0RRR
theorem endpointFull0R : direct dFull0R = (858179794731153116869719326,0) := endpointJoin endpointFull0RL endpointFull0RR
theorem endpointFull0 : direct dFull0 = (3747791477692434876522459814,0) := endpointJoin endpointFull0L endpointFull0R
theorem endpointFull1LLLLLR : direct dFull1LLLLLR = (208112458597761963634039811,0) := endpointJoin endpointS1G0001 endpointS1G0002
theorem endpointFull1LLLLL : direct dFull1LLLLL = (328918972471338274800873448,0) := endpointJoin endpointS1G0000 endpointFull1LLLLLR
theorem endpointFull1LLLLRR : direct dFull1LLLLRR = (176725422142555663722808003,0) := endpointJoin endpointS1G0004 endpointS1G0005
theorem endpointFull1LLLLR : direct dFull1LLLLR = (273907779858716846727984635,0) := endpointJoin endpointS1G0003 endpointFull1LLLLRR
theorem endpointFull1LLLL : direct dFull1LLLL = (602826752330055121528858083,0) := endpointJoin endpointFull1LLLLL endpointFull1LLLLR
theorem endpointFull1LLLRLR : direct dFull1LLLRLR = (149191060925425793151079367,0) := endpointJoin endpointS1G0007 endpointS1G0008
theorem endpointFull1LLLRL : direct dFull1LLLRL = (230038388284931328059729487,0) := endpointJoin endpointS1G0006 endpointFull1LLLRLR
theorem endpointFull1LLLRRL : direct dFull1LLLRRL = (135080431732434131167036508,0) := endpointJoin endpointS1G0009 endpointS1G0010
theorem endpointFull1LLLRRR : direct dFull1LLLRRR = (123364698347800848607702572,0) := endpointJoin endpointS1G0011 endpointS1G0012
theorem endpointFull1LLLRR : direct dFull1LLLRR = (258445130080234979774739080,0) := endpointJoin endpointFull1LLLRRL endpointFull1LLLRRR
theorem endpointFull1LLLR : direct dFull1LLLR = (488483518365166307834468567,0) := endpointJoin endpointFull1LLLRL endpointFull1LLLRR
theorem endpointFull1LLL : direct dFull1LLL = (1091310270695221429363326650,0) := endpointJoin endpointFull1LLLL endpointFull1LLLR
theorem endpointFull1LLRLLR : direct dFull1LLRLLR = (109104584284606593018530920,0) := endpointJoin endpointS1G0014 endpointS1G0015
theorem endpointFull1LLRLL : direct dFull1LLRLL = (166984293327208446166428045,0) := endpointJoin endpointS1G0013 endpointFull1LLRLLR
theorem endpointFull1LLRLRL : direct dFull1LLRLRL = (97231739313305342554629139,0) := endpointJoin endpointS1G0016 endpointS1G0017
theorem endpointFull1LLRLRR : direct dFull1LLRLRR = (94724099577942223839896190,0) := endpointJoin endpointS1G0018 endpointS1G0019
theorem endpointFull1LLRLR : direct dFull1LLRLR = (191955838891247566394525329,0) := endpointJoin endpointFull1LLRLRL endpointFull1LLRLRR
theorem endpointFull1LLRL : direct dFull1LLRL = (358940132218456012560953374,0) := endpointJoin endpointFull1LLRLL endpointFull1LLRLR
theorem endpointFull1LLRRLR : direct dFull1LLRRLR = (85999206383202153347717400,0) := endpointJoin endpointS1G0021 endpointS1G0022
theorem endpointFull1LLRRL : direct dFull1LLRRL = (131065601632979676304431809,0) := endpointJoin endpointS1G0020 endpointFull1LLRRLR
theorem endpointFull1LLRRRL : direct dFull1LLRRRL = (81008036604857730737300287,0) := endpointJoin endpointS1G0023 endpointS1G0024
theorem endpointFull1LLRRRR : direct dFull1LLRRRR = (76553835324829935336991128,0) := endpointJoin endpointS1G0025 endpointS1G0026
theorem endpointFull1LLRRR : direct dFull1LLRRR = (157561871929687666074291415,0) := endpointJoin endpointFull1LLRRRL endpointFull1LLRRRR
theorem endpointFull1LLRR : direct dFull1LLRR = (288627473562667342378723224,0) := endpointJoin endpointFull1LLRRL endpointFull1LLRRR
theorem endpointFull1LLR : direct dFull1LLR = (647567605781123354939676598,0) := endpointJoin endpointFull1LLRL endpointFull1LLRR
theorem endpointFull1LL : direct dFull1LL = (1738877876476344784303003248,0) := endpointJoin endpointFull1LLL endpointFull1LLR
theorem endpointFull1LRLLLR : direct dFull1LRLLLR = (70704987602328938916027321,0) := endpointJoin endpointS1G0028 endpointS1G0029
theorem endpointFull1LRLLL : direct dFull1LRLLL = (107456576760573166876930115,0) := endpointJoin endpointS1G0027 endpointFull1LRLLLR
theorem endpointFull1LRLLRL : direct dFull1LRLLRL = (67269089582843658049776668,0) := endpointJoin endpointS1G0030 endpointS1G0031
theorem endpointFull1LRLLRR : direct dFull1LRLLRR = (64145365796992324854356060,0) := endpointJoin endpointS1G0032 endpointS1G0033
theorem endpointFull1LRLLR : direct dFull1LRLLR = (131414455379835982904132728,0) := endpointJoin endpointFull1LRLLRL endpointFull1LRLLRR
theorem endpointFull1LRLL : direct dFull1LRLL = (238871032140409149781062843,0) := endpointJoin endpointFull1LRLLL endpointFull1LRLLR
theorem endpointFull1LRLRLR : direct dFull1LRLRLR = (59958541794678474822091389,0) := endpointJoin endpointS1G0035 endpointS1G0036
theorem endpointFull1LRLRL : direct dFull1LRLRL = (90946141667775962201911752,0) := endpointJoin endpointS1G0034 endpointFull1LRLRLR
theorem endpointFull1LRLRRL : direct dFull1LRLRRL = (57452588052845637822426410,0) := endpointJoin endpointS1G0037 endpointS1G0038
theorem endpointFull1LRLRRR : direct dFull1LRLRRR = (55143694967005494452944339,0) := endpointJoin endpointS1G0039 endpointS1G0040
theorem endpointFull1LRLRR : direct dFull1LRLRR = (112596283019851132275370749,0) := endpointJoin endpointFull1LRLRRL endpointFull1LRLRRR
theorem endpointFull1LRLR : direct dFull1LRLR = (203542424687627094477282501,0) := endpointJoin endpointFull1LRLRL endpointFull1LRLRR
theorem endpointFull1LRL : direct dFull1LRL = (442413456828036244258345344,0) := endpointJoin endpointFull1LRLL endpointFull1LRLR
theorem endpointFull1LRRLLR : direct dFull1LRRLLR = (52002125537567271966028513,0) := endpointJoin endpointS1G0042 endpointS1G0043
theorem endpointFull1LRRLL : direct dFull1LRRLL = (78763550712143331709094690,0) := endpointJoin endpointS1G0041 endpointFull1LRRLLR
theorem endpointFull1LRRLRL : direct dFull1LRRLRL = (48341889526799107392345647,0) := endpointJoin endpointS1G0044 endpointS1G0045
theorem endpointFull1LRRLRR : direct dFull1LRRLRR = (48382176259579161054658483,0) := endpointJoin endpointS1G0046 endpointS1G0047
theorem endpointFull1LRRLR : direct dFull1LRRLR = (96724065786378268447004130,0) := endpointJoin endpointFull1LRRLRL endpointFull1LRRLRR
theorem endpointFull1LRRL : direct dFull1LRRL = (175487616498521600156098820,0) := endpointJoin endpointFull1LRRLL endpointFull1LRRLR
theorem endpointFull1LRRRLR : direct dFull1LRRRLR = (45934001292553628698236742,0) := endpointJoin endpointS1G0049 endpointS1G0050
theorem endpointFull1LRRRL : direct dFull1LRRRL = (69495776415943516813455699,0) := endpointJoin endpointS1G0048 endpointFull1LRRRLR
theorem endpointFull1LRRRRL : direct dFull1LRRRRL = (44432373855333159190512325,0) := endpointJoin endpointS1G0051 endpointS1G0052
theorem endpointFull1LRRRRR : direct dFull1LRRRRR = (43023886340853604245988272,0) := endpointJoin endpointS1G0053 endpointS1G0054
theorem endpointFull1LRRRR : direct dFull1LRRRR = (87456260196186763436500597,0) := endpointJoin endpointFull1LRRRRL endpointFull1LRRRRR
theorem endpointFull1LRRR : direct dFull1LRRR = (156952036612130280249956296,0) := endpointJoin endpointFull1LRRRL endpointFull1LRRRR
theorem endpointFull1LRR : direct dFull1LRR = (332439653110651880406055116,0) := endpointJoin endpointFull1LRRL endpointFull1LRRR
theorem endpointFull1LR : direct dFull1LR = (774853109938688124664400460,0) := endpointJoin endpointFull1LRL endpointFull1LRR
theorem endpointFull1L : direct dFull1L = (2513730986415032908967403708,0) := endpointJoin endpointFull1LL endpointFull1LR
theorem endpointFull1RLLLLR : direct dFull1RLLLLR = (41067807594401940712924274,0) := endpointJoin endpointS1G0056 endpointS1G0057
theorem endpointFull1RLLLL : direct dFull1RLLLL = (62078364485753495179805458,0) := endpointJoin endpointS1G0055 endpointFull1RLLLLR
theorem endpointFull1RLLLRL : direct dFull1RLLLRL = (39857732295292299713883948,0) := endpointJoin endpointS1G0058 endpointS1G0059
theorem endpointFull1RLLLRR : direct dFull1RLLLRR = (38715517743947810479897348,0) := endpointJoin endpointS1G0060 endpointS1G0061
theorem endpointFull1RLLLR : direct dFull1RLLLR = (78573250039240110193781296,0) := endpointJoin endpointFull1RLLLRL endpointFull1RLLLRR
theorem endpointFull1RLLL : direct dFull1RLLL = (140651614524993605373586754,0) := endpointJoin endpointFull1RLLLL endpointFull1RLLLR
theorem endpointFull1RLLRLR : direct dFull1RLLRLR = (37117530065316126797521259,0) := endpointJoin endpointS1G0063 endpointS1G0064
theorem endpointFull1RLLRL : direct dFull1RLLRL = (56066640883799580294711278,0) := endpointJoin endpointS1G0062 endpointFull1RLLRLR
theorem endpointFull1RLLRRL : direct dFull1RLLRRL = (36122083082533078807310366,0) := endpointJoin endpointS1G0065 endpointS1G0066
theorem endpointFull1RLLRRR : direct dFull1RLLRRR = (35177575863493122066514457,0) := endpointJoin endpointS1G0067 endpointS1G0068
theorem endpointFull1RLLRR : direct dFull1RLLRR = (71299658946026200873824823,0) := endpointJoin endpointFull1RLLRRL endpointFull1RLLRRR
theorem endpointFull1RLLR : direct dFull1RLLR = (127366299829825781168536101,0) := endpointJoin endpointFull1RLLRL endpointFull1RLLRR
theorem endpointFull1RLL : direct dFull1RLL = (268017914354819386542122855,0) := endpointJoin endpointFull1RLLL endpointFull1RLLR
theorem endpointFull1RLRLLR : direct dFull1RLRLLR = (33848135447264535488971906,0) := endpointJoin endpointS1G0070 endpointS1G0071
theorem endpointFull1RLRLL : direct dFull1RLRLL = (51097604901837786032098163,0) := endpointJoin endpointS1G0069 endpointFull1RLRLLR
theorem endpointFull1RLRLRL : direct dFull1RLRLRL = (33015187147127342923866806,0) := endpointJoin endpointS1G0072 endpointS1G0073
theorem endpointFull1RLRLRR : direct dFull1RLRLRR = (32221433033839983431115818,128709108330685814874395) := endpointJoin endpointS1G0074 endpointS1G0075
theorem endpointFull1RLRLR : direct dFull1RLRLR = (65236620180967326354982624,128709108330685814874395) := endpointJoin endpointFull1RLRLRL endpointFull1RLRLRR
theorem endpointFull1RLRL : direct dFull1RLRL = (116334225082805112387080787,128709108330685814874395) := endpointJoin endpointFull1RLRLL endpointFull1RLRLR
theorem endpointFull1RLRRLR : direct dFull1RLRRLR = (31098485411303132851000402,1437563792761783798215511) := endpointJoin endpointS1G0077 endpointS1G0078
theorem endpointFull1RLRRL : direct dFull1RLRRL = (46923053072144098988658927,1734824041563966327435685) := endpointJoin endpointS1G0076 endpointFull1RLRRLR
theorem endpointFull1RLRRRL : direct dFull1RLRRRL = (30391477482822208987093955,2937371323788232757431617) := endpointJoin endpointS1G0079 endpointS1G0080
theorem endpointFull1RLRRRR : direct dFull1RLRRRR = (29715255470436812785455480,4759162560547469445604830) := endpointJoin endpointS1G0081 endpointS1G0082
theorem endpointFull1RLRRR : direct dFull1RLRRR = (60106732953259021772549435,7696533884335702203036447) := endpointJoin endpointFull1RLRRRL endpointFull1RLRRRR
theorem endpointFull1RLRR : direct dFull1RLRR = (107029786025403120761208362,9431357925899668530472132) := endpointJoin endpointFull1RLRRL endpointFull1RLRRR
theorem endpointFull1RLR : direct dFull1RLR = (223364011108208233148289149,9560067034230354345346527) := endpointJoin endpointFull1RLRL endpointFull1RLRR
theorem endpointFull1RL : direct dFull1RL = (491381925463027619690412004,9560067034230354345346527) := endpointJoin endpointFull1RLL endpointFull1RLR
theorem endpointFull1RRLLLR : direct dFull1RRLLLR = (28754425278720246295771483,7829863137634674838360510) := endpointJoin endpointS1G0084 endpointS1G0085
theorem endpointFull1RRLLL : direct dFull1RRLLL = (43367555342994723225291130,10958641076861602652836674) := endpointJoin endpointS1G0083 endpointFull1RRLLLR
theorem endpointFull1RRLLRL : direct dFull1RRLLRL = (28146971678970366339278193,9959869146700421165918456) := endpointJoin endpointS1G0086 endpointS1G0087
theorem endpointFull1RRLLRR : direct dFull1RRLLRR = (27564134647787500350573448,12065080663519162542760638) := endpointJoin endpointS1G0088 endpointS1G0089
theorem endpointFull1RRLLR : direct dFull1RRLLR = (55711106326757866689851641,22024949810219583708679094) := endpointJoin endpointFull1RRLLRL endpointFull1RRLLRR
theorem endpointFull1RRLL : direct dFull1RRLL = (99078661669752589915142771,32983590887081186361515768) := endpointJoin endpointFull1RRLLL endpointFull1RRLLR
theorem endpointFull1RRLRLR : direct dFull1RRLRLR = (26732880486654468571684635,15044323971181943692188866) := endpointJoin endpointS1G0091 endpointS1G0092
theorem endpointFull1RRLRL : direct dFull1RRLRL = (40303676236422665856252896,21841309184513876132736071) := endpointJoin endpointS1G0090 endpointFull1RRLRLR
theorem endpointFull1RRLRRL : direct dFull1RRLRRL = (26205463089950056179499239,16842237840293163556836176) := endpointJoin endpointS1G0093 endpointS1G0094
theorem endpointFull1RRLRRR : direct dFull1RRLRRR = (25698026672999997423895637,18446649114570024311086479) := endpointJoin endpointS1G0095 endpointS1G0096
theorem endpointFull1RRLRR : direct dFull1RRLRR = (51903489762950053603394876,35288886954863187867922655) := endpointJoin endpointFull1RRLRRL endpointFull1RRLRRR
theorem endpointFull1RRLR : direct dFull1RRLR = (92207165999372719459647772,57130196139377064000658726) := endpointJoin endpointFull1RRLRL endpointFull1RRLRR
theorem endpointFull1RRL : direct dFull1RRL = (191285827669125309374790543,90113787026458250362174494) := endpointJoin endpointFull1RRLL endpointFull1RRLR
theorem endpointFull1RRRLLR : direct dFull1RRRLLR = (24971956286613954662310363,20431133608827048563778719) := endpointJoin endpointS1G0098 endpointS1G0099
theorem endpointFull1RRRLL : direct dFull1RRRLL = (37636622217351961722237057,30187818728169164228303722) := endpointJoin endpointS1G0097 endpointFull1RRRLLR
theorem endpointFull1RRRLRL : direct dFull1RRRLRL = (23537882843735355705265704,20569343599287144431393534) := endpointJoin endpointS1G0100 endpointS1G0101
theorem endpointFull1RRRLRR : direct dFull1RRRLRR = (24081658905983557684066855,22165806719352469092376923) := endpointJoin endpointS1G0102 endpointS1G0103
theorem endpointFull1RRRLR : direct dFull1RRRLR = (47619541749718913389332559,42735150318639613523770457) := endpointJoin endpointFull1RRRLRL endpointFull1RRRLRR
theorem endpointFull1RRRL : direct dFull1RRRL = (85256163967070875111569616,72922969046808777752074179) := endpointJoin endpointFull1RRRLL endpointFull1RRRLR
theorem endpointFull1RRRRLR : direct dFull1RRRRLR = (23441208610008938150436933,22786064380019640747329731) := endpointJoin endpointS1G0105 endpointS1G0106
theorem endpointFull1RRRRL : direct dFull1RRRRL = (35319577999055419147339369,34067694505828398244946762) := endpointJoin endpointS1G0104 endpointFull1RRRRLR
theorem endpointFull1RRRRRL : direct dFull1RRRRRL = (23032459236250580496720552,22847334057823730327668678) := endpointJoin endpointS1G0107 endpointS1G0108
theorem endpointFull1RRRRRR : direct dFull1RRRRRR = (13265309639999248767762315,13255789464637475545921081) := endpointJoin endpointS1G0109 endpointS1G0110
theorem endpointFull1RRRRR : direct dFull1RRRRR = (36297768876249829264482867,36103123522461205873589759) := endpointJoin endpointFull1RRRRRL endpointFull1RRRRRR
theorem endpointFull1RRRR : direct dFull1RRRR = (71617346875305248411822236,70170818028289604118536521) := endpointJoin endpointFull1RRRRL endpointFull1RRRRR
theorem endpointFull1RRR : direct dFull1RRR = (156873510842376123523391852,143093787075098381870610700) := endpointJoin endpointFull1RRRL endpointFull1RRRR
theorem endpointFull1RR : direct dFull1RR = (348159338511501432898182395,233207574101556632232785194) := endpointJoin endpointFull1RRL endpointFull1RRR
theorem endpointFull1R : direct dFull1R = (839541263974529052588594399,242767641135786986578131721) := endpointJoin endpointFull1RL endpointFull1RR
theorem endpointFull1 : direct dFull1 = (3353272250389561961555998107,242767641135786986578131721) := endpointJoin endpointFull1L endpointFull1R
#print axioms endpointFull0
#print axioms endpointFull1
end Table19
