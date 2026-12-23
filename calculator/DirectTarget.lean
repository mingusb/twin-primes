import DirectLedger
import DirectTotal

namespace PrimeWindows.Brun.Endpoint
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19

/-- Only the block arithmetic enters this bound. The unknown excess
of actual counts over table values remains explicit. -/
theorem direct_bound :
    brun ≤ common + partialSum (10^17) + extraCap (missedIn (expand dFull0) + missedIn (expand dFull1) : ℕ) :=
  upper_receipt (s:=dFull0) (t:=dFull1) okFull0 okFull1 endpointFull0 endpointFull1

private theorem tolerate {b r a n : ℝ}
    (h : b ≤ r+a+extraCap n) (u : a ≤ 1.834700669442)
    (p : r ≤ 0.2344526767) (f : n ≤ 148552689) : b < 2.0760116452 := by
  unfold extraCap at h
  linarith only [h,u,p,f]

/-- An error budget for undercounts across the two decades. Overcounts
need no restriction. Neither first moment occurs here. -/
theorem tolerant (a : highStart) (s : smoothHi)
    (f : (missedIn (expand dFull0) + missedIn (expand dFull1) : ℕ) ≤ 148552689) : upperTarget :=
  @tolerate brun common (partialSum (10^17)) (missedIn (expand dFull0) + missedIn (expand dFull1) : ℕ) direct_bound a s
    (Nat.cast_le.mpr f |>.trans_eq (by norm_num))

theorem clean {xs ys : List Row}
    (x : Census xs) (y : Census ys) :
    missedIn xs + missedIn ys = 0 := by rw [exact x,exact y,Nat.add_zero]

private theorem sharpen {b r a : ℝ} {n : ℕ}
    (h : b ≤ r+a+extraCap n) (u : a ≤ 1.834700669442)
    (f : n = 0) :
    b ≤ r+1.841558965528946209851500326200 ∧
    (r ≤ 0.2344526767 → b < 2.07601164223) := by
  rw [f,Nat.cast_zero] at h
  unfold extraCap at h
  exact ⟨by linarith only [h,u],fun p => by linarith only [h,u,p]⟩

theorem count_only (a : highStart)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    brun ≤ common+1.841558965528946209851500326200 ∧
    (common ≤ 0.2344526767 → brun < 2.07601164223) :=
  @sharpen brun common (partialSum (10^17)) (missedIn (expand dFull0) + missedIn (expand dFull1) : ℕ) direct_bound a (clean x y)

private theorem printed {r : ℝ} (h : 1.8347006694411 < r ∧ r < 1.8347006694417) :
    r ≤ 1.834700669442 := by linarith only [h.2]

theorem measured (h : Compensated.Reported) (t : smoothHi)
    (m : (missedIn (expand dFull0) + missedIn (expand dFull1) : ℕ) ≤ 148552689) : upperTarget :=
  tolerant (printed (Compensated.reading h)) t m

#print axioms direct_bound
#print axioms tolerant
#print axioms count_only
#print axioms measured

end
end PrimeWindows.Brun.Endpoint
