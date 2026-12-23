module
public import RightPart0
public import RightPart1
public import RightPart2
public import RightPart3

@[expose] public section

open PrimeWindows.checks
namespace Table19

theorem rightTotalJoin {s t : Book} {a b : Nat}
    (h : rightPrice s = a) (k : rightPrice t = b) :
    rightPrice (.join s t) = a+b := by rw [rightPrice,h,k]

theorem rightTotalFull0LLR : rightPrice dFull0LLR = 1055989959714536947433266198 := rightTotalJoin rightTotalS0G0001 rightTotalS0G0002
theorem rightTotalFull0LL : rightPrice dFull0LL = 2005261866980437284855676910 := rightTotalJoin rightTotalS0G0000 rightTotalFull0LLR
theorem rightTotalFull0LRR : rightPrice dFull0LRR = 528214170559370146234536704 := rightTotalJoin rightTotalS0G0004 rightTotalS0G0005
theorem rightTotalFull0LR : rightPrice dFull0LR = 884315314482790864945432553 := rightTotalJoin rightTotalS0G0003 rightTotalFull0LRR
theorem rightTotalFull0L : rightPrice dFull0L = 2889577181463228149801109463 := rightTotalJoin rightTotalFull0LL rightTotalFull0LR
theorem rightTotalFull0RLR : rightPrice dFull0RLR = 349278215338240030729687654 := rightTotalJoin rightTotalS0G0007 rightTotalS0G0008
theorem rightTotalFull0RL : rightPrice dFull0RL = 546153980424252201692866286 := rightTotalJoin rightTotalS0G0006 rightTotalFull0RLR
theorem rightTotalFull0RRR : rightPrice dFull0RRR = 164053135479146309315612431 := rightTotalJoin rightTotalS0G0010 rightTotalS0G0011
theorem rightTotalFull0RR : rightPrice dFull0RR = 312022949213588966688862404 := rightTotalJoin rightTotalS0G0009 rightTotalFull0RRR
theorem rightTotalFull0R : rightPrice dFull0R = 858176929637841168381728690 := rightTotalJoin rightTotalFull0RL rightTotalFull0RR
theorem rightTotalFull0 : rightPrice dFull0 = 3747754111101069318182838153 := rightTotalJoin rightTotalFull0L rightTotalFull0R
theorem rightTotalFull1LLLLLR : rightPrice dFull1LLLLLR = 208112009023826612318968806 := rightTotalJoin rightTotalS1G0001 rightTotalS1G0002
theorem rightTotalFull1LLLLL : rightPrice dFull1LLLLL = 328918232458185225109941667 := rightTotalJoin rightTotalS1G0000 rightTotalFull1LLLLLR
theorem rightTotalFull1LLLLRR : rightPrice dFull1LLLLRR = 176725106682743343885518645 := rightTotalJoin rightTotalS1G0004 rightTotalS1G0005
theorem rightTotalFull1LLLLR : rightPrice dFull1LLLLR = 273907274593978791225264784 := rightTotalJoin rightTotalS1G0003 rightTotalFull1LLLLRR
theorem rightTotalFull1LLLL : rightPrice dFull1LLLL = 602825507052164016335206451 := rightTotalJoin rightTotalFull1LLLLL rightTotalFull1LLLLR
theorem rightTotalFull1LLLRLR : rightPrice dFull1LLLRLR = 149190834437134177930797852 := rightTotalJoin rightTotalS1G0007 rightTotalS1G0008
theorem rightTotalFull1LLLRL : rightPrice dFull1LLLRL = 230038029341119639476527499 := rightTotalJoin rightTotalS1G0006 rightTotalFull1LLLRLR
theorem rightTotalFull1LLLRRL : rightPrice dFull1LLLRRL = 135080245247602007539085251 := rightTotalJoin rightTotalS1G0009 rightTotalS1G0010
theorem rightTotalFull1LLLRRR : rightPrice dFull1LLLRRR = 123364542184148260236542428 := rightTotalJoin rightTotalS1G0011 rightTotalS1G0012
theorem rightTotalFull1LLLRR : rightPrice dFull1LLLRR = 258444787431750267775627679 := rightTotalJoin rightTotalFull1LLLRRL rightTotalFull1LLLRRR
theorem rightTotalFull1LLLR : rightPrice dFull1LLLR = 488482816772869907252155178 := rightTotalJoin rightTotalFull1LLLRL rightTotalFull1LLLRR
theorem rightTotalFull1LLL : rightPrice dFull1LLL = 1091308323825033923587361629 := rightTotalJoin rightTotalFull1LLLL rightTotalFull1LLLR
theorem rightTotalFull1LLRLLR : rightPrice dFull1LLRLLR = 109104461471252083105367447 := rightTotalJoin rightTotalS1G0014 rightTotalS1G0015
theorem rightTotalFull1LLRLL : rightPrice dFull1LLRLL = 166984101595605862710001516 := rightTotalJoin rightTotalS1G0013 rightTotalFull1LLRLLR
theorem rightTotalFull1LLRLRL : rightPrice dFull1LLRLRL = 97231637252522631987754751 := rightTotalJoin rightTotalS1G0016 rightTotalS1G0017
theorem rightTotalFull1LLRLRR : rightPrice dFull1LLRLRR = 94724006423521585914891690 := rightTotalJoin rightTotalS1G0018 rightTotalS1G0019
theorem rightTotalFull1LLRLR : rightPrice dFull1LLRLR = 191955643676044217902646441 := rightTotalJoin rightTotalFull1LLRLRL rightTotalFull1LLRLRR
theorem rightTotalFull1LLRL : rightPrice dFull1LLRL = 358939745271650080612647957 := rightTotalJoin rightTotalFull1LLRLL rightTotalFull1LLRLR
theorem rightTotalFull1LLRRLR : rightPrice dFull1LLRRLR = 85999129268931697218950948 := rightTotalJoin rightTotalS1G0021 rightTotalS1G0022
theorem rightTotalFull1LLRRL : rightPrice dFull1LLRRL = 131065482264372779304547991 := rightTotalJoin rightTotalS1G0020 rightTotalFull1LLRRLR
theorem rightTotalFull1LLRRRL : rightPrice dFull1LLRRRL = 81007967999924261219267639 := rightTotalJoin rightTotalS1G0023 rightTotalS1G0024
theorem rightTotalFull1LLRRRR : rightPrice dFull1LLRRRR = 76553773902845510928731057 := rightTotalJoin rightTotalS1G0025 rightTotalS1G0026
theorem rightTotalFull1LLRRR : rightPrice dFull1LLRRR = 157561741902769772147998696 := rightTotalJoin rightTotalFull1LLRRRL rightTotalFull1LLRRRR
theorem rightTotalFull1LLRR : rightPrice dFull1LLRR = 288627224167142551452546687 := rightTotalJoin rightTotalFull1LLRRL rightTotalFull1LLRRR
theorem rightTotalFull1LLR : rightPrice dFull1LLR = 647566969438792632065194644 := rightTotalJoin rightTotalFull1LLRL rightTotalFull1LLRR
theorem rightTotalFull1LL : rightPrice dFull1LL = 1738875293263826555652556273 := rightTotalJoin rightTotalFull1LLL rightTotalFull1LLR
theorem rightTotalFull1LRLLLR : rightPrice dFull1LRLLLR = 70704935022065652978408443 := rightTotalJoin rightTotalS1G0028 rightTotalS1G0029
theorem rightTotalFull1LRLLL : rightPrice dFull1LRLLL = 107456495821665292012044521 := rightTotalJoin rightTotalS1G0027 rightTotalFull1LRLLLR
theorem rightTotalFull1LRLLRL : rightPrice dFull1LRLLRL = 67269041883307597116427329 := rightTotalJoin rightTotalS1G0030 rightTotalS1G0031
theorem rightTotalFull1LRLLRR : rightPrice dFull1LRLLRR = 64145322332955625851155711 := rightTotalJoin rightTotalS1G0032 rightTotalS1G0033
theorem rightTotalFull1LRLLR : rightPrice dFull1LRLLR = 131414364216263222967583040 := rightTotalJoin rightTotalFull1LRLLRL rightTotalFull1LRLLRR
theorem rightTotalFull1LRLL : rightPrice dFull1LRLL = 238870860037928514979627561 := rightTotalJoin rightTotalFull1LRLLL rightTotalFull1LRLLR
theorem rightTotalFull1LRLRLR : rightPrice dFull1LRLRLR = 59958503705478814515105584 := rightTotalJoin rightTotalS1G0035 rightTotalS1G0036
theorem rightTotalFull1LRLRL : rightPrice dFull1LRLRL = 90946083263560326435848846 := rightTotalJoin rightTotalS1G0034 rightTotalFull1LRLRLR
theorem rightTotalFull1LRLRRL : rightPrice dFull1LRLRRL = 57452553014708873927924613 := rightTotalJoin rightTotalS1G0037 rightTotalS1G0038
theorem rightTotalFull1LRLRRR : rightPrice dFull1LRLRRR = 55143662629764616322545343 := rightTotalJoin rightTotalS1G0039 rightTotalS1G0040
theorem rightTotalFull1LRLRR : rightPrice dFull1LRLRR = 112596215644473490250469956 := rightTotalJoin rightTotalFull1LRLRRL rightTotalFull1LRLRRR
theorem rightTotalFull1LRLR : rightPrice dFull1LRLR = 203542298908033816686318802 := rightTotalJoin rightTotalFull1LRLRL rightTotalFull1LRLRR
theorem rightTotalFull1LRL : rightPrice dFull1LRL = 442413158945962331665946363 := rightTotalJoin rightTotalFull1LRLL rightTotalFull1LRLR
theorem rightTotalFull1LRRLLR : rightPrice dFull1LRRLLR = 52002096705105348725675708 := rightTotalJoin rightTotalS1G0042 rightTotalS1G0043
theorem rightTotalFull1LRRLL : rightPrice dFull1LRRLL = 78763506628800088500089266 := rightTotalJoin rightTotalS1G0041 rightTotalFull1LRRLLR
theorem rightTotalFull1LRRLRL : rightPrice dFull1LRRLRL = 48341863648134458908497809 := rightTotalJoin rightTotalS1G0044 rightTotalS1G0045
theorem rightTotalFull1LRRLRR : rightPrice dFull1LRRLRR = 48382151221716778979184534 := rightTotalJoin rightTotalS1G0046 rightTotalS1G0047
theorem rightTotalFull1LRRLR : rightPrice dFull1LRRLR = 96724014869851237887682343 := rightTotalJoin rightTotalFull1LRRLRL rightTotalFull1LRRLRR
theorem rightTotalFull1LRRL : rightPrice dFull1LRRL = 175487521498651326387771609 := rightTotalJoin rightTotalFull1LRRLL rightTotalFull1LRRLR
theorem rightTotalFull1LRRRLR : rightPrice dFull1LRRRLR = 45933978672575749393861818 := rightTotalJoin rightTotalS1G0049 rightTotalS1G0050
theorem rightTotalFull1LRRRL : rightPrice dFull1LRRRL = 69495741906882090177892211 := rightTotalJoin rightTotalS1G0048 rightTotalFull1LRRRLR
theorem rightTotalFull1LRRRRL : rightPrice dFull1LRRRRL = 44432352659008786176428375 := rightTotalJoin rightTotalS1G0051 rightTotalS1G0052
theorem rightTotalFull1LRRRRR : rightPrice dFull1LRRRRR = 43023866438758376391971649 := rightTotalJoin rightTotalS1G0053 rightTotalS1G0054
theorem rightTotalFull1LRRRR : rightPrice dFull1LRRRR = 87456219097767162568400024 := rightTotalJoin rightTotalFull1LRRRRL rightTotalFull1LRRRRR
theorem rightTotalFull1LRRR : rightPrice dFull1LRRR = 156951961004649252746292235 := rightTotalJoin rightTotalFull1LRRRL rightTotalFull1LRRRR
theorem rightTotalFull1LRR : rightPrice dFull1LRR = 332439482503300579134063844 := rightTotalJoin rightTotalFull1LRRL rightTotalFull1LRRR
theorem rightTotalFull1LR : rightPrice dFull1LR = 774852641449262910800010207 := rightTotalJoin rightTotalFull1LRL rightTotalFull1LRR
theorem rightTotalFull1L : rightPrice dFull1L = 2513727934713089466452566480 := rightTotalJoin rightTotalFull1LL rightTotalFull1LR
theorem rightTotalFull1RLLLLR : rightPrice dFull1RLLLLR = 41067789423573289133696123 := rightTotalJoin rightTotalS1G0056 rightTotalS1G0057
theorem rightTotalFull1RLLLL : rightPrice dFull1RLLLL = 62078336812979149767657683 := rightTotalJoin rightTotalS1G0055 rightTotalFull1RLLLLR
theorem rightTotalFull1RLLLRL : rightPrice dFull1RLLLRL = 39857715156903782757305470 := rightTotalJoin rightTotalS1G0058 rightTotalS1G0059
theorem rightTotalFull1RLLLRR : rightPrice dFull1RLLLRR = 38715501553015783195704046 := rightTotalJoin rightTotalS1G0060 rightTotalS1G0061
theorem rightTotalFull1RLLLR : rightPrice dFull1RLLLR = 78573216709919565953009516 := rightTotalJoin rightTotalFull1RLLLRL rightTotalFull1RLLLRR
theorem rightTotalFull1RLLL : rightPrice dFull1RLLL = 140651553522898715720667199 := rightTotalJoin rightTotalFull1RLLLL rightTotalFull1RLLLR
theorem rightTotalFull1RLLRLR : rightPrice dFull1RLLRLR = 37117515155691671483395838 := rightTotalJoin rightTotalS1G0063 rightTotalS1G0064
theorem rightTotalFull1RLLRL : rightPrice dFull1RLLRL = 56066618209955040641843269 := rightTotalJoin rightTotalS1G0062 rightTotalFull1RLLRLR
theorem rightTotalFull1RLLRRL : rightPrice dFull1RLLRRL = 36122068944979870952464242 := rightTotalJoin rightTotalS1G0065 rightTotalS1G0066
theorem rightTotalFull1RLLRRR : rightPrice dFull1RLLRRR = 35177562439950367284257448 := rightTotalJoin rightTotalS1G0067 rightTotalS1G0068
theorem rightTotalFull1RLLRR : rightPrice dFull1RLLRR = 71299631384930238236721690 := rightTotalJoin rightTotalFull1RLLRRL rightTotalFull1RLLRRR
theorem rightTotalFull1RLLR : rightPrice dFull1RLLR = 127366249594885278878564959 := rightTotalJoin rightTotalFull1RLLRL rightTotalFull1RLLRR
theorem rightTotalFull1RLL : rightPrice dFull1RLL = 268017803117783994599232158 := rightTotalJoin rightTotalFull1RLLL rightTotalFull1RLLR
theorem rightTotalFull1RLRLLR : rightPrice dFull1RLRLLR = 33848122998072429833664496 := rightTotalJoin rightTotalS1G0070 rightTotalS1G0071
theorem rightTotalFull1RLRLL : rightPrice dFull1RLRLL = 51097585992051492020271915 := rightTotalJoin rightTotalS1G0069 rightTotalFull1RLRLLR
theorem rightTotalFull1RLRLRL : rightPrice dFull1RLRLRL = 33015175290117076560499994 := rightTotalJoin rightTotalS1G0072 rightTotalS1G0073
theorem rightTotalFull1RLRLRR : rightPrice dFull1RLRLRR = 32221421728020701349905116 := rightTotalJoin rightTotalS1G0074 rightTotalS1G0075
theorem rightTotalFull1RLRLR : rightPrice dFull1RLRLR = 65236597018137777910405110 := rightTotalJoin rightTotalFull1RLRLRL rightTotalFull1RLRLRR
theorem rightTotalFull1RLRL : rightPrice dFull1RLRL = 116334183010189269930677025 := rightTotalJoin rightTotalFull1RLRLL rightTotalFull1RLRLR
theorem rightTotalFull1RLRRLR : rightPrice dFull1RLRRLR = 31098474863362090012112641 := rightTotalJoin rightTotalS1G0077 rightTotalS1G0078
theorem rightTotalFull1RLRRL : rightPrice dFull1RLRRL = 46923037066199033482616149 := rightTotalJoin rightTotalS1G0076 rightTotalFull1RLRRLR
theorem rightTotalFull1RLRRRL : rightPrice dFull1RLRRRL = 30391467398852238768411164 := rightTotalJoin rightTotalS1G0079 rightTotalS1G0080
theorem rightTotalFull1RLRRRR : rightPrice dFull1RLRRRR = 29715245820689472676493411 := rightTotalJoin rightTotalS1G0081 rightTotalS1G0082
theorem rightTotalFull1RLRRR : rightPrice dFull1RLRRR = 60106713219541711444904575 := rightTotalJoin rightTotalFull1RLRRRL rightTotalFull1RLRRRR
theorem rightTotalFull1RLRR : rightPrice dFull1RLRR = 107029750285740744927520724 := rightTotalJoin rightTotalFull1RLRRL rightTotalFull1RLRRR
theorem rightTotalFull1RLR : rightPrice dFull1RLR = 223363933295930014858197749 := rightTotalJoin rightTotalFull1RLRL rightTotalFull1RLRR
theorem rightTotalFull1RL : rightPrice dFull1RL = 491381736413714009457429907 := rightTotalJoin rightTotalFull1RLL rightTotalFull1RLR
theorem rightTotalFull1RRLLLR : rightPrice dFull1RRLLLR = 28754416229883668969342269 := rightTotalJoin rightTotalS1G0084 rightTotalS1G0085
theorem rightTotalFull1RRLLL : rightPrice dFull1RRLLL = 43367541623505991488631997 := rightTotalJoin rightTotalS1G0083 rightTotalFull1RRLLLR
theorem rightTotalFull1RRLLRL : rightPrice dFull1RRLLRL = 28146963000295304030380581 := rightTotalJoin rightTotalS1G0086 rightTotalS1G0087
theorem rightTotalFull1RRLLRR : rightPrice dFull1RRLLRR = 27564126317169280750037326 := rightTotalJoin rightTotalS1G0088 rightTotalS1G0089
theorem rightTotalFull1RRLLR : rightPrice dFull1RRLLR = 55711089317464584780417907 := rightTotalJoin rightTotalFull1RRLLRL rightTotalFull1RRLLRR
theorem rightTotalFull1RRLL : rightPrice dFull1RRLL = 99078630940970576269049904 := rightTotalJoin rightTotalFull1RRLLL rightTotalFull1RRLLR
theorem rightTotalFull1RRLRLR : rightPrice dFull1RRLRLR = 26732872640391840028920934 := rightTotalJoin rightTotalS1G0091 rightTotalS1G0092
theorem rightTotalFull1RRLRL : rightPrice dFull1RRLRL = 40303664348939081898921735 := rightTotalJoin rightTotalS1G0090 rightTotalFull1RRLRLR
theorem rightTotalFull1RRLRRL : rightPrice dFull1RRLRRL = 26205455543651288977170703 := rightTotalJoin rightTotalS1G0093 rightTotalS1G0094
theorem rightTotalFull1RRLRRR : rightPrice dFull1RRLRRR = 25698019409904607882643102 := rightTotalJoin rightTotalS1G0095 rightTotalS1G0096
theorem rightTotalFull1RRLRR : rightPrice dFull1RRLRR = 51903474953555896859813805 := rightTotalJoin rightTotalFull1RRLRRL rightTotalFull1RRLRRR
theorem rightTotalFull1RRLR : rightPrice dFull1RRLR = 92207139302494978758735540 := rightTotalJoin rightTotalFull1RRLRL rightTotalFull1RRLRR
theorem rightTotalFull1RRL : rightPrice dFull1RRL = 191285770243465555027785444 := rightTotalJoin rightTotalFull1RRLL rightTotalFull1RRLR
theorem rightTotalFull1RRRLLR : rightPrice dFull1RRRLLR = 24971949419534676987907612 := rightTotalJoin rightTotalS1G0098 rightTotalS1G0099
theorem rightTotalFull1RRRLL : rightPrice dFull1RRRLL = 37636611820025127970133112 := rightTotalJoin rightTotalS1G0097 rightTotalFull1RRRLLR
theorem rightTotalFull1RRRLRL : rightPrice dFull1RRRLRL = 23537876483410641717284762 := rightTotalJoin rightTotalS1G0100 rightTotalS1G0101
theorem rightTotalFull1RRRLRR : rightPrice dFull1RRRLRR = 24081652509675431156182071 := rightTotalJoin rightTotalS1G0102 rightTotalS1G0103
theorem rightTotalFull1RRRLR : rightPrice dFull1RRRLR = 47619528993086072873466833 := rightTotalJoin rightTotalFull1RRRLRL rightTotalFull1RRRLRR
theorem rightTotalFull1RRRL : rightPrice dFull1RRRL = 85256140813111200843599945 := rightTotalJoin rightTotalFull1RRRLL rightTotalFull1RRRLR
theorem rightTotalFull1RRRRLR : rightPrice dFull1RRRRLR = 23441202542250074289636770 := rightTotalJoin rightTotalS1G0105 rightTotalS1G0106
theorem rightTotalFull1RRRRL : rightPrice dFull1RRRRL = 35319568817071424160131281 := rightTotalJoin rightTotalS1G0104 rightTotalFull1RRRRLR
theorem rightTotalFull1RRRRRL : rightPrice dFull1RRRRRL = 23032453373752734370354888 := rightTotalJoin rightTotalS1G0107 rightTotalS1G0108
theorem rightTotalFull1RRRRRR : rightPrice dFull1RRRRRR = 13265306307680282312948316 := rightTotalJoin rightTotalS1G0109 rightTotalS1G0110
theorem rightTotalFull1RRRRR : rightPrice dFull1RRRRR = 36297759681433016683303204 := rightTotalJoin rightTotalFull1RRRRRL rightTotalFull1RRRRRR
theorem rightTotalFull1RRRR : rightPrice dFull1RRRR = 71617328498504440843434485 := rightTotalJoin rightTotalFull1RRRRL rightTotalFull1RRRRR
theorem rightTotalFull1RRR : rightPrice dFull1RRR = 156873469311615641687034430 := rightTotalJoin rightTotalFull1RRRL rightTotalFull1RRRR
theorem rightTotalFull1RR : rightPrice dFull1RR = 348159239555081196714819874 := rightTotalJoin rightTotalFull1RRL rightTotalFull1RRR
theorem rightTotalFull1R : rightPrice dFull1R = 839540975968795206172249781 := rightTotalJoin rightTotalFull1RL rightTotalFull1RR
theorem rightTotalFull1 : rightPrice dFull1 = 3353268910681884672624816261 := rightTotalJoin rightTotalFull1L rightTotalFull1R
#print axioms rightTotalFull0
#print axioms rightTotalFull1
end Table19
