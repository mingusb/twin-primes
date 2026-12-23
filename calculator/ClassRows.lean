import ClassInput

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H : Finset ℕ} {x : ℕ} {φ : Test} {d : Data H x} {D : ∀ t, Data H t}
open TrialBounds
namespace Selective
open Recompute FiniteRows Renewal Buchstab Knots
open FullRoots

def Enough (H : Finset ℕ) :=
  ∃ v : Table, ∃ o : ℕ → Other, ∃ η : ℝ, 0<η ∧
    ∃ᶠ x in atTop, η < useful fixedTest (data H v o x)

theorem by_portion {v : Table} {o : ℕ → Other}
    (adm : Admissible H) (u : Portion fixedTest (data H v o)) : Enough H := by
  obtain ⟨r,p,t⟩ := u
  refine ⟨v,o,r*0.00000631105459/2,by positivity,?_⟩
  apply t.mono
  rintro x ⟨S,h,l,q⟩
  exact (half_lt_self (show (0:ℝ)< r*0.00000631105459 by positivity)).trans_le
    (mass_share adm h l (by norm_num) (fun i hi => under_either (q i hi)))

theorem by_signal (z : Signal H) : Enough H := by
  obtain ⟨v,o,e,p,t⟩ := z
  exact ⟨v,o,e,p,t.mono fun x s => s.trans_le (net_le fixedTest _)⟩

theorem capture (enough : ∀ H : Finset ℕ, H.card=34 → Admissible H → Enough H) :
    Captures Follows := by
  intro H c a
  obtain ⟨v,o,e,p,t⟩ := enough H c a
  exact holds fixedNarrow c a (outer_valid H v o) p t

theorem combined (enough : ∀ H : Finset ℕ, H.card=34 → Admissible H → Enough H) :
    Differences.Rows Follows ∧ Differences.Rows After ∧
    5596 ≤ Tally Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 := by
  have w := capture enough
  have z : Captures After := by
    intro H a adm
    obtain ⟨i,f,j,g,l,d⟩ := w H a adm
    exact ⟨i,f,j,g,l,after_rate d⟩
  exact ⟨Differences.all w,Differences.all z,Modular.Last.result w,Modular.Last.result z⟩

theorem via_mixture (u : ∀ H : Finset ℕ, H.card=34 → Admissible H →
    ∃ v : Table, ∃ o : ℕ → Other, Portion fixedTest (data H v o)) :
    Differences.Rows Follows ∧ Differences.Rows After ∧
    5596 ≤ Tally Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 := by
  apply combined
  intro H c adm
  obtain ⟨v,o,p⟩ := u H c adm
  exact by_portion adm p

#print axioms by_signal
#print axioms via_mixture
end Selective

end
end PrimeWindows.Gap.Frequency
