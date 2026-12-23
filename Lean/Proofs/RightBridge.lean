module
public import RightThreshold

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

attribute [local irreducible] partialSum common brun
variable {d e : ℝ} {n : ℕ}

def interval (d e : ℝ) :=
  partialSum (10^17)+coarse-totalCost d e ≤ partialSum (10^19)

theorem increase (h : interval d e) (w : n ≤ nPairs) :
    coarse + earned n - totalCost d e ≤ brun - partialSum (10^17) := by
  unfold interval at h
  linarith only [h, extra w]

theorem raised (h : interval d e) (w : n ≤ nPairs)
    (s : 1.834700669441 ≤ partialSum (10^17)) : offer n (10*d+e) ≤ brun := by
  have y := increase h w
  unfold offer
  unfold totalCost at y
  linarith only [y,s]

theorem improves (h : interval d e) (w : 37786380897 ≤ nPairs)
    (s : 1.834700669441 ≤ partialSum (10^17)) (D : 10*d+e ≤ 1485526895) :
    1.84180169704896 < brun :=
  (obey (n:=37786380897) D (by norm_num; exact cutoff.1) le_rfl).trans_le (raised h w s)

theorem stronger (h : interval d e) (w : 22936291797 ≤ nPairs)
    (s : 1.834700669441 ≤ partialSum (10^17)) (D : 10*d+e ≤ 526895) :
    1.84180169704896 < brun :=
  (obey (n:=22936291797) D (by norm_num; exact cutoff.2.2.1) le_rfl).trans_le (raised h w s)

theorem combined (h : interval d e) (u : Under (10^17) dFull0 d)
    (v : Under (10^18) dFull1 e) (z : Prefix17) (tail : smoothHi) :
    (10*d+e ≤ 1485526895 → 37786380897 ≤ nPairs →
      1.84180169704896 < brun ∧ brun < 2.0760116452) ∧
    (10*d+e ≤ 526895 → 22936291797 ≤ nPairs →
      1.84180169704896 < brun ∧ brun < 2.07601164223) := by
  have l : 1.834700669441 ≤ partialSum (10^17) := le_trans (by norm_num) z.1
  have U := upper_target u v (show highStart from z.2.trans (by norm_num)) tail
  exact ⟨fun k a => ⟨improves h a l k,U.1 k⟩,fun k a => ⟨stronger h a l k,U.2 k⟩⟩

#print axioms increase
#print axioms combined

end
end PrimeWindows.Brun.Running.Extra
