module
public import FinePart0
public import FinePart1
public import FinePart2

@[expose] public section

open PrimeWindows.checks
namespace Table19

theorem combineFine {s t : Book} {x y : Nat} (h : reprice s = x) (k : reprice t = y) :
    reprice (.join s t) = x+y := by rw [reprice,h,k]

theorem fineFull1LLLLLR : reprice dFull1LLLLLR = 0 := combineFine fineS1G0001 fineS1G0002
theorem fineFull1LLLLL : reprice dFull1LLLLL = 0 := combineFine fineS1G0000 fineFull1LLLLLR
theorem fineFull1LLLLRR : reprice dFull1LLLLRR = 0 := combineFine fineS1G0004 fineS1G0005
theorem fineFull1LLLLR : reprice dFull1LLLLR = 0 := combineFine fineS1G0003 fineFull1LLLLRR
theorem fineFull1LLLL : reprice dFull1LLLL = 0 := combineFine fineFull1LLLLL fineFull1LLLLR
theorem fineFull1LLLRLR : reprice dFull1LLLRLR = 0 := combineFine fineS1G0007 fineS1G0008
theorem fineFull1LLLRL : reprice dFull1LLLRL = 0 := combineFine fineS1G0006 fineFull1LLLRLR
theorem fineFull1LLLRRL : reprice dFull1LLLRRL = 0 := combineFine fineS1G0009 fineS1G0010
theorem fineFull1LLLRRR : reprice dFull1LLLRRR = 0 := combineFine fineS1G0011 fineS1G0012
theorem fineFull1LLLRR : reprice dFull1LLLRR = 0 := combineFine fineFull1LLLRRL fineFull1LLLRRR
theorem fineFull1LLLR : reprice dFull1LLLR = 0 := combineFine fineFull1LLLRL fineFull1LLLRR
theorem fineFull1LLL : reprice dFull1LLL = 0 := combineFine fineFull1LLLL fineFull1LLLR
theorem fineFull1LLRLLR : reprice dFull1LLRLLR = 0 := combineFine fineS1G0014 fineS1G0015
theorem fineFull1LLRLL : reprice dFull1LLRLL = 0 := combineFine fineS1G0013 fineFull1LLRLLR
theorem fineFull1LLRLRL : reprice dFull1LLRLRL = 0 := combineFine fineS1G0016 fineS1G0017
theorem fineFull1LLRLRR : reprice dFull1LLRLRR = 0 := combineFine fineS1G0018 fineS1G0019
theorem fineFull1LLRLR : reprice dFull1LLRLR = 0 := combineFine fineFull1LLRLRL fineFull1LLRLRR
theorem fineFull1LLRL : reprice dFull1LLRL = 0 := combineFine fineFull1LLRLL fineFull1LLRLR
theorem fineFull1LLRRLR : reprice dFull1LLRRLR = 0 := combineFine fineS1G0021 fineS1G0022
theorem fineFull1LLRRL : reprice dFull1LLRRL = 0 := combineFine fineS1G0020 fineFull1LLRRLR
theorem fineFull1LLRRRL : reprice dFull1LLRRRL = 0 := combineFine fineS1G0023 fineS1G0024
theorem fineFull1LLRRRR : reprice dFull1LLRRRR = 0 := combineFine fineS1G0025 fineS1G0026
theorem fineFull1LLRRR : reprice dFull1LLRRR = 0 := combineFine fineFull1LLRRRL fineFull1LLRRRR
theorem fineFull1LLRR : reprice dFull1LLRR = 0 := combineFine fineFull1LLRRL fineFull1LLRRR
theorem fineFull1LLR : reprice dFull1LLR = 0 := combineFine fineFull1LLRL fineFull1LLRR
theorem fineFull1LL : reprice dFull1LL = 0 := combineFine fineFull1LLL fineFull1LLR
theorem fineFull1LRLLLR : reprice dFull1LRLLLR = 0 := combineFine fineS1G0028 fineS1G0029
theorem fineFull1LRLLL : reprice dFull1LRLLL = 0 := combineFine fineS1G0027 fineFull1LRLLLR
theorem fineFull1LRLLRL : reprice dFull1LRLLRL = 0 := combineFine fineS1G0030 fineS1G0031
theorem fineFull1LRLLRR : reprice dFull1LRLLRR = 0 := combineFine fineS1G0032 fineS1G0033
theorem fineFull1LRLLR : reprice dFull1LRLLR = 0 := combineFine fineFull1LRLLRL fineFull1LRLLRR
theorem fineFull1LRLL : reprice dFull1LRLL = 0 := combineFine fineFull1LRLLL fineFull1LRLLR
theorem fineFull1LRLRLR : reprice dFull1LRLRLR = 0 := combineFine fineS1G0035 fineS1G0036
theorem fineFull1LRLRL : reprice dFull1LRLRL = 0 := combineFine fineS1G0034 fineFull1LRLRLR
theorem fineFull1LRLRRL : reprice dFull1LRLRRL = 0 := combineFine fineS1G0037 fineS1G0038
theorem fineFull1LRLRRR : reprice dFull1LRLRRR = 0 := combineFine fineS1G0039 fineS1G0040
theorem fineFull1LRLRR : reprice dFull1LRLRR = 0 := combineFine fineFull1LRLRRL fineFull1LRLRRR
theorem fineFull1LRLR : reprice dFull1LRLR = 0 := combineFine fineFull1LRLRL fineFull1LRLRR
theorem fineFull1LRL : reprice dFull1LRL = 0 := combineFine fineFull1LRLL fineFull1LRLR
theorem fineFull1LRRLLR : reprice dFull1LRRLLR = 0 := combineFine fineS1G0042 fineS1G0043
theorem fineFull1LRRLL : reprice dFull1LRRLL = 0 := combineFine fineS1G0041 fineFull1LRRLLR
theorem fineFull1LRRLRL : reprice dFull1LRRLRL = 0 := combineFine fineS1G0044 fineS1G0045
theorem fineFull1LRRLRR : reprice dFull1LRRLRR = 0 := combineFine fineS1G0046 fineS1G0047
theorem fineFull1LRRLR : reprice dFull1LRRLR = 0 := combineFine fineFull1LRRLRL fineFull1LRRLRR
theorem fineFull1LRRL : reprice dFull1LRRL = 0 := combineFine fineFull1LRRLL fineFull1LRRLR
theorem fineFull1LRRRLR : reprice dFull1LRRRLR = 0 := combineFine fineS1G0049 fineS1G0050
theorem fineFull1LRRRL : reprice dFull1LRRRL = 0 := combineFine fineS1G0048 fineFull1LRRRLR
theorem fineFull1LRRRRL : reprice dFull1LRRRRL = 0 := combineFine fineS1G0051 fineS1G0052
theorem fineFull1LRRRRR : reprice dFull1LRRRRR = 0 := combineFine fineS1G0053 fineS1G0054
theorem fineFull1LRRRR : reprice dFull1LRRRR = 0 := combineFine fineFull1LRRRRL fineFull1LRRRRR
theorem fineFull1LRRR : reprice dFull1LRRR = 0 := combineFine fineFull1LRRRL fineFull1LRRRR
theorem fineFull1LRR : reprice dFull1LRR = 0 := combineFine fineFull1LRRL fineFull1LRRR
theorem fineFull1LR : reprice dFull1LR = 0 := combineFine fineFull1LRL fineFull1LRR
theorem fineFull1L : reprice dFull1L = 0 := combineFine fineFull1LL fineFull1LR
theorem fineFull1RLLLLR : reprice dFull1RLLLLR = 0 := combineFine fineS1G0056 fineS1G0057
theorem fineFull1RLLLL : reprice dFull1RLLLL = 0 := combineFine fineS1G0055 fineFull1RLLLLR
theorem fineFull1RLLLRL : reprice dFull1RLLLRL = 0 := combineFine fineS1G0058 fineS1G0059
theorem fineFull1RLLLRR : reprice dFull1RLLLRR = 0 := combineFine fineS1G0060 fineS1G0061
theorem fineFull1RLLLR : reprice dFull1RLLLR = 0 := combineFine fineFull1RLLLRL fineFull1RLLLRR
theorem fineFull1RLLL : reprice dFull1RLLL = 0 := combineFine fineFull1RLLLL fineFull1RLLLR
theorem fineFull1RLLRLR : reprice dFull1RLLRLR = 0 := combineFine fineS1G0063 fineS1G0064
theorem fineFull1RLLRL : reprice dFull1RLLRL = 0 := combineFine fineS1G0062 fineFull1RLLRLR
theorem fineFull1RLLRRL : reprice dFull1RLLRRL = 0 := combineFine fineS1G0065 fineS1G0066
theorem fineFull1RLLRRR : reprice dFull1RLLRRR = 0 := combineFine fineS1G0067 fineS1G0068
theorem fineFull1RLLRR : reprice dFull1RLLRR = 0 := combineFine fineFull1RLLRRL fineFull1RLLRRR
theorem fineFull1RLLR : reprice dFull1RLLR = 0 := combineFine fineFull1RLLRL fineFull1RLLRR
theorem fineFull1RLL : reprice dFull1RLL = 0 := combineFine fineFull1RLLL fineFull1RLLR
theorem fineFull1RLRLLR : reprice dFull1RLRLLR = 0 := combineFine fineS1G0070 fineS1G0071
theorem fineFull1RLRLL : reprice dFull1RLRLL = 0 := combineFine fineS1G0069 fineFull1RLRLLR
theorem fineFull1RLRLRL : reprice dFull1RLRLRL = 0 := combineFine fineS1G0072 fineS1G0073
theorem fineFull1RLRLRR : reprice dFull1RLRLRR = 128617120147813441049806 := combineFine fineS1G0074 fineS1G0075
theorem fineFull1RLRLR : reprice dFull1RLRLR = 128617120147813441049806 := combineFine fineFull1RLRLRL fineFull1RLRLRR
theorem fineFull1RLRL : reprice dFull1RLRL = 128617120147813441049806 := combineFine fineFull1RLRLL fineFull1RLRLR
theorem fineFull1RLRRLR : reprice dFull1RLRRLR = 1437243002564697647905707 := combineFine fineS1G0077 fineS1G0078
theorem fineFull1RLRRL : reprice dFull1RLRRL = 1734394022712526608564373 := combineFine fineS1G0076 fineFull1RLRRLR
theorem fineFull1RLRRRL : reprice dFull1RLRRRL = 2936942286155191016227642 := combineFine fineS1G0079 fineS1G0080
theorem fineFull1RLRRRR : reprice dFull1RLRRRR = 4758654899639758083064531 := combineFine fineS1G0081 fineS1G0082
theorem fineFull1RLRRR : reprice dFull1RLRRR = 7695597185794949099292173 := combineFine fineFull1RLRRRL fineFull1RLRRRR
theorem fineFull1RLRR : reprice dFull1RLRR = 9429991208507475707856546 := combineFine fineFull1RLRRL fineFull1RLRRR
theorem fineFull1RLR : reprice dFull1RLR = 9558608328655289148906352 := combineFine fineFull1RLRL fineFull1RLRR
theorem fineFull1RL : reprice dFull1RL = 9558608328655289148906352 := combineFine fineFull1RLL fineFull1RLR
theorem fineFull1RRLLLR : reprice dFull1RRLLLR = 7829284026010468571124113 := combineFine fineS1G0084 fineS1G0085
theorem fineFull1RRLLL : reprice dFull1RRLLL = 10957786739616235274124434 := combineFine fineS1G0083 fineFull1RRLLLR
theorem fineFull1RRLLRL : reprice dFull1RRLLRL = 9959268266619397512512098 := combineFine fineS1G0086 fineS1G0087
theorem fineFull1RRLLRR : reprice dFull1RRLLRR = 12064475226186644624984023 := combineFine fineS1G0088 fineS1G0089
theorem fineFull1RRLLR : reprice dFull1RRLLR = 22023743492806042137496121 := combineFine fineFull1RRLLRL fineFull1RRLLRR
theorem fineFull1RRLL : reprice dFull1RRLL = 32981530232422277411620555 := combineFine fineFull1RRLLL fineFull1RRLLR
theorem fineFull1RRLRLR : reprice dFull1RRLRLR = 15043738515505696182732149 := combineFine fineS1G0091 fineS1G0092
theorem fineFull1RRLRL : reprice dFull1RRLRL = 21840423976740825664336721 := combineFine fineS1G0090 fineFull1RRLRLR
theorem fineFull1RRLRRL : reprice dFull1RRLRRL = 16841680485904920482512609 := combineFine fineS1G0093 fineS1G0094
theorem fineFull1RRLRRR : reprice dFull1RRLRRR = 18446129573203664911567397 := combineFine fineS1G0095 fineS1G0096
theorem fineFull1RRLRR : reprice dFull1RRLRR = 35287810059108585394080006 := combineFine fineFull1RRLRRL fineFull1RRLRRR
theorem fineFull1RRLR : reprice dFull1RRLR = 57128234035849411058416727 := combineFine fineFull1RRLRL fineFull1RRLRR
theorem fineFull1RRL : reprice dFull1RRL = 90109764268271688470037282 := combineFine fineFull1RRLL fineFull1RRLR
theorem fineFull1RRRLLR : reprice dFull1RRRLLR = 20430685674259961535312553 := combineFine fineS1G0098 fineS1G0099
theorem fineFull1RRRLL : reprice dFull1RRRLL = 30187127809690243208947558 := combineFine fineS1G0097 fineFull1RRRLLR
theorem fineFull1RRRLRL : reprice dFull1RRRLRL = 20568965999452783920237804 := combineFine fineS1G0100 fineS1G0101
theorem fineFull1RRRLRR : reprice dFull1RRRLRR = 22165472938320829387438237 := combineFine fineS1G0102 fineS1G0103
theorem fineFull1RRRLR : reprice dFull1RRRLR = 42734438937773613307676041 := combineFine fineFull1RRRLRL fineFull1RRRLRR
theorem fineFull1RRRL : reprice dFull1RRRL = 72921566747463856516623599 := combineFine fineFull1RRRLL fineFull1RRRLR
theorem fineFull1RRRRLR : reprice dFull1RRRRLR = 22785829334456690550030324 := combineFine fineS1G0105 fineS1G0106
theorem fineFull1RRRRL : reprice dFull1RRRRL = 34067316692974306416417613 := combineFine fineS1G0104 fineFull1RRRRLR
theorem fineFull1RRRRRL : reprice dFull1RRRRRL = 22847168775137075514343224 := combineFine fineS1G0107 fineS1G0108
theorem fineFull1RRRRRR : reprice dFull1RRRRRR = 13255726182446087428201711 := combineFine fineS1G0109 fineS1G0110
theorem fineFull1RRRRR : reprice dFull1RRRRR = 36102894957583162942544935 := combineFine fineFull1RRRRRL fineFull1RRRRRR
theorem fineFull1RRRR : reprice dFull1RRRR = 70170211650557469358962548 := combineFine fineFull1RRRRL fineFull1RRRRR
theorem fineFull1RRR : reprice dFull1RRR = 143091778398021325875586147 := combineFine fineFull1RRRL fineFull1RRRR
theorem fineFull1RR : reprice dFull1RR = 233201542666293014345623429 := combineFine fineFull1RRL fineFull1RRR
theorem fineFull1R : reprice dFull1R = 242760150994948303494529781 := combineFine fineFull1RL fineFull1RR
theorem fineFull1 : reprice dFull1 = 242760150994948303494529781 := combineFine fineFull1L fineFull1R
#print axioms fineFull1
end Table19
