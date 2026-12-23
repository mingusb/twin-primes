module
public import DirectLedger
public import DirectTotal

@[expose] public section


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



#print axioms direct_bound
#print axioms count_only

end
end PrimeWindows.Brun.Endpoint
