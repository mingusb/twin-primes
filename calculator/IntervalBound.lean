import Blocks
import PhaseA
import PhaseB
import PhaseC
import PhaseD
import PhaseE
import PhaseF
import PhaseG
import PhaseH
import PhaseI
import PhaseJ
import PhaseK
import PhaseL
import PhaseM
import PhaseN
import PhaseO
import PhaseP
import PhaseQ
import PhaseR
import PhaseS
import PhaseT
import PhaseU

/-!
A general count using the verified table. No prime distribution
or weight assumption is used for the count in one residue class.
-/
namespace Calculator.Interval
open PrimeWindows PrimeWindows.Gap Flanks Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem complete : ∀ i < 119, frame i = true := by
  intro i hi
  interval_cases i
  · exact maskCase0
  · exact maskCase1
  · exact maskCase2
  · exact maskCase3
  · exact maskCase4
  · exact maskCase5
  · exact maskCase6
  · exact maskCase7
  · exact maskCase8
  · exact maskCase9
  · exact maskCase10
  · exact maskCase11
  · exact maskCase12
  · exact maskCase13
  · exact maskCase14
  · exact maskCase15
  · exact maskCase16
  · exact maskCase17
  · exact maskCase18
  · exact maskCase19
  · exact maskCase20
  · exact maskCase21
  · exact maskCase22
  · exact maskCase23
  · exact maskCase24
  · exact maskCase25
  · exact maskCase26
  · exact maskCase27
  · exact maskCase28
  · exact maskCase29
  · exact maskCase30
  · exact maskCase31
  · exact maskCase32
  · exact maskCase33
  · exact maskCase34
  · exact maskCase35
  · exact maskCase36
  · exact maskCase37
  · exact maskCase38
  · exact maskCase39
  · exact maskCase40
  · exact maskCase41
  · exact maskCase42
  · exact maskCase43
  · exact maskCase44
  · exact maskCase45
  · exact maskCase46
  · exact maskCase47
  · exact maskCase48
  · exact maskCase49
  · exact maskCase50
  · exact maskCase51
  · exact maskCase52
  · exact maskCase53
  · exact maskCase54
  · exact maskCase55
  · exact maskCase56
  · exact maskCase57
  · exact maskCase58
  · exact maskCase59
  · exact maskCase60
  · exact maskCase61
  · exact maskCase62
  · exact maskCase63
  · exact maskCase64
  · exact maskCase65
  · exact maskCase66
  · exact maskCase67
  · exact maskCase68
  · exact maskCase69
  · exact maskCase70
  · exact maskCase71
  · exact maskCase72
  · exact maskCase73
  · exact maskCase74
  · exact maskCase75
  · exact maskCase76
  · exact maskCase77
  · exact maskCase78
  · exact maskCase79
  · exact maskCase80
  · exact maskCase81
  · exact maskCase82
  · exact maskCase83
  · exact maskCase84
  · exact maskCase85
  · exact maskCase86
  · exact maskCase87
  · exact maskCase88
  · exact maskCase89
  · exact maskCase90
  · exact maskCase91
  · exact maskCase92
  · exact maskCase93
  · exact maskCase94
  · exact maskCase95
  · exact maskCase96
  · exact maskCase97
  · exact maskCase98
  · exact maskCase99
  · exact maskCase100
  · exact maskCase101
  · exact maskCase102
  · exact maskCase103
  · exact maskCase104
  · exact maskCase105
  · exact maskCase106
  · exact maskCase107
  · exact maskCase108
  · exact maskCase109
  · exact maskCase110
  · exact maskCase111
  · exact maskCase112
  · exact maskCase113
  · exact maskCase114
  · exact maskCase115
  · exact maskCase116
  · exact maskCase117
  · exact maskCase118

def blockCount (x : ℕ) : ℕ := 225 * lengthAt x (step*10471) * 1690

theorem block_bound {S : Finset ℕ} {Z a x : ℕ} (enough : 67 ≤ Z)
    (sub : S ⊆ ShiftTest.band x) (ok : ∀ i ∈ S, Clear h34 Z i)
    (modulo : ∀ i ∈ S, i%qstep = a) :
    S.card ≤ blockCount x := by
  have valid : ∀ p ∈ ([47,53,59,61,67] : List ℕ),
      Nat.Prime p ∧ p ≤ Z ∧ 10471 ≤ p*2^8 := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by omega, by decide⟩
  exact blocks_cap (wheel43 (by omega : 43 ≤ Z)) (by decide : 0 < 10471)
    (by decide) sub ok modulo valid (merge complete)

/-- The new count can be used together with any existing upper estimate
for the same set. The smooth weight cap is a separate input. -/
theorem counted {x a Z R : ℕ} {z : Bare.Trial h34} (w : Flanks.Witness z Z R)
    (enough : 67 ≤ Z) (sub : z.s ⊆ ShiftTest.band x)
    (modulo : ∀ i ∈ z.s, i%qstep = a) {B : ℝ}
    (old : ((starts z Z R).card : ℝ) ≤ B)
    (fee : w.U * min B (blockCount x : ℝ) ≤ smoothBudget) :
    Flanks.charge z Z R ≤ Schur.newMass := by
  classical
  have bound : (starts z Z R).card ≤ blockCount x :=
    block_bound (a:=a) enough ((filter_subset _ _).trans sub)
      (fun _ h => (mem_filter.mp h).2.1) (fun i h => modulo i (mem_filter.mp h).1)
  exact w.from_count (le_min old (by exact_mod_cast bound)) fee

theorem example_count : blockCount (10^22) = 380250 := by decide +kernel

#print axioms block_bound
#print axioms counted
#eval (step,10471,225,1690,67,blockCount (10^22))

end Calculator.Interval
