import FineResult

/-! Two comparisons with fixed empirical inputs. The first cancels the
common prefix. The second keeps the coarser Platt--Trudgian/Sergaev
finite upper bound and does not require the center moments. -/
namespace PrimeWindows.Brun
open Table19 checks
noncomputable section
set_option maxHeartbeats 1600000

theorem increment {xs ys : List Row}
    (hx : Covers (10^17) (10^18) xs) (hy : Covers (10^18) (10^19) ys)
    (mx : moment xs = first.mass) (my : moment ys = second.mass)
    (px : Paid first xs) (py : Paid second ys) :
    0.0071010272869044313303331 + 0.000000000321062292067807212167 ≤
      partialSum (10^19) - partialSum (10^17) := by
  have h := (receipt hx mx px first_ok).1
  have k := (receipt hy my py second_ok).1
  norm_num [K,first,second] at h k
  linarith only [h,k]

theorem coarse_remainder (h : partialSum (10^19) ≤ 1.84180921261947)
    (data : Census (expand dFull1)) :
    finiteRemainder ≤ 1.841566452468475051696505470219 := by
  have c := fine_paid okFull1 data (show 10^19 ≤ Y from le_rfl)
  rw [fineFull1] at c
  have g := prefix_nonneg (10^18)
  unfold finiteRemainder Y
  norm_num [K] at c g h ⊢
  linarith only [h,c,g]

theorem coarse_gain (h : partialSum (10^19) ≤ 1.84180921261947)
    (data : Census (expand dFull1)) :
    0.000022397204340537840424529781 ≤
      1.84158884967281558953693 - finiteRemainder := by
  linarith only [coarse_remainder h data]

theorem coarse_whole (h : partialSum (10^19) ≤ 1.84180921261947)
    (data : Census (expand dFull1)) (t : TailInput) : brun < 2.0760191292 := by
  unfold TailInput at t
  rw [smooth_sum.tsum_eq] at t
  unfold smoothPart at t
  linarith only [t,coarse_remainder h data]

#print axioms increment
#print axioms coarse_remainder
#print axioms coarse_gain
#print axioms coarse_whole
end
end PrimeWindows.Brun
