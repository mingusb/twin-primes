module
public import GapBare

@[expose] public section


/-! Exact rational reserves from the published bounds and from the
improved moment estimates. Every tolerance is on the same normalized
average. In particular these are *absolute* masses, not probabilities. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

def ε : ℝ := 0.00000000000001
def baseMass : ℝ := 0.0000005256317
def newMass : ℝ := 0.0000027508576

namespace Trial
variable {H : Finset ℕ} (z : Trial H)

def Moments (P D V : ℝ) : Prop :=
  P - ε ≤ z.prime ∧ z.total ≤ D + ε ∧ z.discarded ≤ V + ε

theorem baseline (two : ∀ n ∈ z.s, (hits H n).card ≤ 2)
    (data : z.Moments 0.9553671275858655 0.95536081653125 0.000003194) :
    baseMass < z.pairMass := by
  have h := z.price (by norm_num : (1:ℝ) < 3.46505511)
    (by norm_num : (0:ℝ) ≤ 1.40567045) (by norm_num) two
  obtain ⟨a,b,c⟩ := data
  unfold ε at a b c
  unfold baseMass
  linarith only [h,a,b,c]

theorem improved (two : ∀ n ∈ z.s, (hits H n).card ≤ 2)
    {P D : ℝ} (m : Projection.LossData P D)
    (data : z.Moments P D m.full.h.v) : newMass < z.pairMass := by
  have h := z.price (by norm_num : (1:ℝ) < 2.07738867)
    (by norm_num : (0:ℝ) ≤ 1.92817016) (by norm_num) two
  obtain ⟨a,b,c⟩ := data
  obtain ⟨u,v⟩ := Projection.endpoints m
  unfold ε at a b c
  unfold newMass
  linarith only [h,a,b,c,u,v,m.full.h.vc]

theorem relative : 5.233 * baseMass < newMass := by
  norm_num [baseMass,newMass]

#print axioms baseline
#print axioms improved
#print axioms relative
end Trial
end
end PrimeWindows.Gap.Bare
