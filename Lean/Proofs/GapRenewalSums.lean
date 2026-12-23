module
public import GapSumPart0
public import GapSumPart1
public import GapSumPart2
public import GapSumPart3

@[expose] public section


/-! Bounds on the first three low-threshold sums. The columns are the
ceiling of M^(33/2) in units 10^(-24). Every inequality uses integers. -/
namespace PrimeWindows.Gap.Renewal
open Knots

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

def checkRoot (m z : ℕ) : Bool :=
  decide (m^33 ≤ (z*10^174)^2)

def fitsRoots (m z : List ℕ) : Bool :=
  (m.length == 16) && (z.length == 16) && (m.zipWith checkRoot z).all id

def upper1 : List ℕ := [
  1205214811902,543379207801,245048428883,110702976871,
  50177180748,22856171783,10480695605,4846169989,
  2263219017,1069304017,511952028,248734468,
  122827013,61734253,31618472,5982437907]

theorem fits1 : fitsRoots steps1 upper1 = true := by decide +kernel

def upper2 : List ℕ := [
  521781580360,240940612119,111575903590,51892657771,
  24276059754,11441146704,5440996803,2615087803,
  1272120466,627278747,313984932,159738260,
  82705646,43632061,23475881,3673339660]

theorem fits2 : fitsRoots steps2 upper2 = true := by decide +kernel

def upper3 : List ℕ := [
  2454246880200,1088462105840,481856995452,213246260533,
  94490868050,41991978761,18748716838,8424962490,
  3816737993,1746297774,808365743,379183395,
  180545284,87401585,43076269,9301591976]

theorem fits3 : fitsRoots steps3 upper3 = true := by decide +kernel

def upper4 : List ℕ := [
  6382996151100,2868124725927,1284295611468,573918198986,
  256342607504,114627067782,51404892287,23160062008,
  10501425571,4800935316,2217010446,1035878282,
  490614967,235950793,115400320,21113757617]

theorem fits4 : fitsRoots steps4 upper4 = true := by decide +kernel

def upper5 : List ℕ := [
  172020550194,78213165976,35741352249,16440048708,
  7623283702,3569147358,1689859599,810307296,
  394046450,194601530,97725196,49955695,
  26024225,13829916,7502749,1438702535]

theorem fits5 : fitsRoots steps5 upper5 = true := by decide +kernel

def upper6 : List ℕ := [
  148950114006,65798291214,29267929856,13133135428,
  5955790006,2734595762,1273513117,602538601,
  290035659,142236979,71154381,36342366,
  18969958,10127310,5531943,1330053772]

theorem fits6 : fitsRoots steps6 upper6 = true := by decide +kernel

def upper7 : List ℕ := [
  7773630986452,3571484052135,1633050790082,744067951544,
  338277508511,153679445196,69875842108,31850573445,
  14578192968,6712000768,3114195719,1458577663,
  690895861,331579648,161498906,24516575858]

theorem fits7 : fitsRoots steps7 upper7 = true := by decide +kernel

def upper8 : List ℕ := [
  3477381298195,1591876175468,727609020224,332541864359,
  152202075704,69875286249,32232609414,14965131270,
  7004918161,3311467437,1583729188,767475850,
  377485460,188744364,96065455,14991705317]

theorem fits8 : fitsRoots steps8 upper8 = true := by decide +kernel

def upper9 : List ℕ := [
  443333850510,197275428090,87980243380,39385414392,
  17726255428,8034229495,3673237863,1696852934,
  793215042,375816554,180739634,88344991,
  43950801,22282130,11523287,2591857879]

theorem fits9 : fitsRoots steps9 upper9 = true := by decide +kernel

def upper10 : List ℕ := [
  51041836808,23190261098,10651622525,4954751512,
  2338137364,1121187299,547173946,272151098,
  138104874,71578281,37922410,20548201,
  11393431,6466806,3757382,731594898]

theorem fits10 : fitsRoots steps10 upper10 = true := by decide +kernel

def upper11 : List ℕ := [
  13288390360046,6013757414462,2704963107377,1210746939943,
  540017439091,240359649235,106932121806,47628692637,
  21275274582,9548004687,4313098013,1964619863,
  904119705,421178329,198956406,34300030288]

theorem fits11 : fitsRoots steps11 upper11 = true := by decide +kernel

def upper12 : List ℕ := [
  1007083974367,442959087967,195177508814,86304271152,
  38367417281,17180294254,7763604947,3547008583,
  1641214842,770417214,367493035,178372997,
  88225525,44524632,22948867,5305806380]

theorem fits12 : fitsRoots steps12 upper12 = true := by decide +kernel

def upper13 : List ℕ := [
  1426482204585,659796468919,304768332974,140763158771,
  65096085739,30185325938,14056580346,6583928376,
  3106567772,1479029946,711682249,346628623,
  171168792,85831988,43765216,6714057412]

theorem fits13 : fitsRoots steps13 upper13 = true := by decide +kernel

def upper : List (List ℕ) := [
  upper1,upper2,upper3,upper4,upper5,upper6,upper7,upper8,upper9,upper10,upper11,upper12,upper13]

def steps : List (List ℕ) := [
  steps1,steps2,steps3,steps4,steps5,steps6,steps7,steps8,steps9,steps10,steps11,steps12,steps13]

theorem actualSteps : lines.map (fun a => limits.map (allowance (poly a))) = steps := by
  simp only [lines,steps,List.map_cons,List.map_nil,
    steps1_ok,steps2_ok,steps3_ok,steps4_ok,steps5_ok,steps6_ok,
    steps7_ok,steps8_ok,steps9_ok,steps10_ok,steps11_ok,steps12_ok,steps13_ok]

theorem fitsAll : (steps.zipWith fitsRoots upper).all id = true := by
  simp only [steps,upper,List.zipWith_cons_cons,List.zipWith_nil_left,List.all_cons,
    List.all_nil, fits1,fits2,fits3,fits4,fits5,fits6,fits7,fits8,fits9,fits10,fits11,
    fits12,fits13,id_eq,Bool.and_true]

def delta (a : Line) : ℕ :=
  ((a.knots.drop 78).map (fun z => (z.1-z.2).natAbs)).foldr max 0

def column (f : Line → ℕ) (i : ℕ) :=
  (lines.zipWith (fun a row => f a * row[i]?.getD 0) upper).sum

def contribution (f : Line → ℕ) (i : ℕ) :=
  (if i = 15 then 92 else 1) * column f i ^ 2

def totalCost (f : Line → ℕ) :=
  ((List.range 16).map (contribution f)).sum * 65360000000 * 10^17

theorem row_cap : totalCost Line.v ≤ 140741907*10^78 ∧
    totalCost Line.u ≤ 111962366*10^78 ∧ totalCost delta ≤ 139660189*10^78 := by
  decide +kernel

#print axioms actualSteps
#print axioms fitsAll
#print axioms row_cap

end PrimeWindows.Gap.Renewal
