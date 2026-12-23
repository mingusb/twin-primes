import MeasuredDefs
import GroupWindow
import PrimeCertified

namespace Calculator.BenchSignals
open PrimeWindows.Brun PrimeWindows.Brun.Pole PrimeWindows.Brun.Pole.Gu
open PrimeWindows.Brun.Running PrimeWindows.Brun.Running.Extra
open PrimeWindows.Brun.Endpoint PrimeWindows.checks Table19

noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

attribute [local irreducible] common brun partialSum
theorem individual {d e : ℝ}
    (u : 1.834700669441 ≤ partialSum (10^17))
    (a : Over (10^17) dFull0 d) (b : Over (10^18) dFull1 e)
    (r : recorded survey) :
    reportedConstant beyondBlock (drift d e) ≤ brun := by
  unfold reportedConstant beyondBlock drift
  linarith only [(extended r u a b).trans (includes _)]

theorem by_total {d e : ℝ} {n : ℕ}
    (u : 1.834700669441 ≤ partialSum (10^17))
    (a : Over (10^17) dFull0 d) (b : Over (10^18) dFull1 e) (m : n ≤ nPairs) :
    reportedConstant (pricePairs n) (drift d e) ≤ brun := by
  have z := improve_only a b n m
  unfold reportedConstant pricePairs drift
  unfold coarse earned at z
  linarith only [u,z]

theorem different_tail {d e t : ℝ} (s : highStart)
    (a : Under (10^17) dFull0 d) (b : Under (10^18) dFull1 e)
    (m : common ≤ t) : brun ≤ priceUpper t (drift d e) := by
  have w := from_counts a b
  change partialSum (10^17) ≤ 1.834700669442 at s
  unfold billHigh at w
  unfold priceUpper drift
  linarith only [w,s,m,b.1]

theorem with_totals {t : ℝ} (u : Prefix17)
    (a : Census (PrimeWindows.Brun.expand dFull0)) (b : Census (PrimeWindows.Brun.expand dFull1))
    (v : Positions) (r : recorded survey) (m : common ≤ t) :
    fullLower beyondBlock ≤ brun ∧ brun ≤ fullUpper t := by
  unfold fullLower beyondBlock fullUpper
  have p : 1.834700669441 ≤ partialSum (10^17) := u.1.trans' (by norm_num)
  refine ⟨?_,?_⟩
  · linarith only [(moments r p v a b).trans (includes _)]
  linarith only [m,tighter u v a b]

theorem new_tail (lo : Lower normal) (hi : Upper normal)
    {e : ℕ → ℕ → Entry} (f : Formula normal e) (s : ∀ N, SquareSums (e N)) :
    common ≤ productTail := proof_tail lo hi f s

theorem grouped {d : ℝ} (w : GroupPrice.budgetAt d) :
    PrimeWindows.Benchmark.CountLimit (groupCredit d) := GroupPrice.limit w le_rfl

theorem concrete : pricePairs 41389777370 ≤ beyondBlock ∧
    groupCredit 0.00147003 = GroupPrice.newRate ∧ productTail < integralTail ∧
    integralTail < priorTail := by
  norm_num [pricePairs,beyondBlock,groupCredit,GroupPrice.newRate,priorTail,integralTail,productTail]

#print axioms individual
#print axioms by_total
#print axioms different_tail
#print axioms with_totals
#print axioms new_tail
#print axioms grouped

end
end Calculator.BenchSignals
