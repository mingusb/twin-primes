module
public import RightTotal
public import RightBridge

@[expose] public section


namespace PrimeWindows.Brun.Running.Extra
open Finset PrimeWindows.checks Real Endpoint Table19
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

attribute [local irreducible] partialSum common brun
variable {d e : ℝ} {n : ℕ}

theorem from_reports (s : Over (10^17) dFull0 d) (t : Over (10^18) dFull1 e) :
    interval d e := paired okFull0 okFull1 rightTotalFull0 rightTotalFull1 s t

theorem raw (s : Census (expand dFull0)) (t : Census (expand dFull1)) :
    interval 0 0 := from_reports (accurate s).1 (accurate t).1

/-- A list of additional pairs can replace all three sums of positions.
The original and extra counts are explicit inputs. -/
theorem without_positions (s : Census (expand dFull0)) (t : Census (expand dFull1))
    (p : 1.834700669441 ≤ partialSum (10^17)) :
    (22931022816 ≤ nPairs → 1.84180169704896 < brun) ∧
    (37686311347 ≤ nPairs → 1.84180170 < brun) := by
  have k := raised (raw s t) (n:=nPairs) le_rfl p
  rw [mul_zero,add_zero] at k
  exact ⟨fun h => ((numeric nPairs).1.mpr h).trans_le k,
    fun h => ((numeric nPairs).2.mpr h).trans_le k⟩

theorem common_margin (s : Margin (10^17) dFull0 d) (t : Margin (10^18) dFull1 e)
    (p : 0 ≤ d) (q : 0 ≤ e) (z : Prefix17) (tail : smoothHi) :
    (10*d+e ≤ 1485526895 → 37786380897 ≤ nPairs →
      1.84180169704896 < brun ∧ brun < 2.0760116452) ∧
    (10*d+e ≤ 526895 → 22936291797 ≤ nPairs →
      1.84180169704896 < brun ∧ brun < 2.07601164223) := by
  obtain ⟨a,b⟩ := abs_bound s p
  obtain ⟨c,r⟩ := abs_bound t q
  exact combined (from_reports a c) b r z tail

theorem improve_only (s : Over (10^17) dFull0 d) (t : Over (10^18) dFull1 e)
    (n : ℕ) (w : n ≤ nPairs) :
    partialSum (10^17) + coarse + earned n - 2*(10*d+e)/10^18 ≤ brun := by
  have v := increase (from_reports s t) w
  unfold totalCost at v
  linarith only [v]

#print axioms common_margin
#print axioms without_positions
#print axioms improve_only

end
end PrimeWindows.Brun.Running.Extra
