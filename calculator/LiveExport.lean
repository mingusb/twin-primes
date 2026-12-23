import PaperRoutes
import LivePool
open Lean Elab Command Calculator Calculator.LiveValues Calculator.BenchSignals

run_cmd do
  let names := [``liveP, ``liveOld, ``liveNew, ``liveScore, ``liveMass, ``liveC, ``liveJ,
    ``fullPool, ``livePool, ``liveStrip, ``livePair, ``gainLate, ``supplyLate, ``scaleLate, ``capLate,
    ``liveSwitch, ``liveCorrection, ``pairBudget, ``LateWindow.room,
    ``ChenCharge.guarantee, ``ChenCharge.priced, ``ChenCharge.crossing, ``ChenCharge.denseJ,
    ``beyondBlock, ``pricePairs, ``reportedConstant, ``priorTail, ``integralTail, ``productTail,
    ``priceUpper, ``fullLower, ``fullUpper, ``groupCredit,
    ``directTripleCredit, ``bothSixCredits, ``missingAtNine,
    ``sizes34, ``sizes50, ``directDiscount, ``drift, ``chargeDrift, ``lowerDrift,
    ``upperDrift, ``earnedSix, ``switchedLi, ``fullLi, ``Switching.base20,
    ``SharedWindow.upperRate, ``Switching.Revised.rate]
  let env ← getEnv
  match names.mapM (exportOne env) with
  | .ok fs => IO.println (Json.mkObj fs).compress
  | .error s => throwError "{s}"
