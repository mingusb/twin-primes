import NextLocal

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H : Finset ℕ} {x : ℕ} {φ : Test} {d : Data H x} {D : ∀ t, Data H t}
open TrialBounds
namespace Selective
open FullRoots Modular.Next

/-- One pattern per forbidden set suffices. The subset of successful
residue classes need not be independent of the pattern or the scale. -/
theorem adaptive (p : ∀ S : Finset ℕ, S.card < 5596 → ∃ H ∈ pool S, Enough H) :
    5596 ≤ Tally Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 := by
  have r (E : ℕ → Prop) (t : ∀ d, Follows d → E d) :
      5596 ≤ Tally E 0 1000000 := by
    by_contra! a
    obtain ⟨S,k,_,q,_⟩ := obstruction t a
    obtain ⟨H,w,z⟩ := p S k
    exact q H w z
  exact ⟨r _ (fun _ h => h), r _ (fun _ h => after_rate h)⟩

def moving (S : Finset ℕ) :=
  ∃ (v : Finset ℕ → Table) (o : Finset ℕ → ℕ → Other) (e : ℝ), 0 < e ∧
    ∃ᶠ x in atTop, ∃ H ∈ pool S, e < useful fixedTest (data H (v H) (o H) x)

theorem moves {S : Finset ℕ} : moving S ↔ ∃ H ∈ pool S, Enough H := by
  constructor
  · rintro ⟨v,o,e,q,u⟩
    obtain ⟨H,h,t⟩ := (frequently_exists_finset (pool S)).mp u
    exact ⟨H,h,v H,o H,e,q,t⟩
  rintro ⟨H,h,v,o,e,q,u⟩
  exact ⟨fun _ => v,fun _ => o,e,q,u.mono fun _ t => ⟨H,h,t⟩⟩

theorem by_moving (p : ∀ S : Finset ℕ, S.card < 5596 → moving S) :
    5596 ≤ Tally Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 :=
  adaptive (fun S s => moves.mp (p S s))

theorem from_density (p : ∀ S : Finset ℕ, S.card < 5596 →
    ∃ H ∈ pool S, ∃ v : Table, ∃ o : ℕ → Other, Portion fixedTest (data H v o)) :
    5596 ≤ Tally Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 := by
  apply adaptive
  intro S k
  obtain ⟨H,h,v,o,q⟩ := p S k
  exact ⟨H,h,by_portion (mem_pool.mp h).2.2.1 q⟩

#print axioms moves
#print axioms by_moving
#print axioms from_density
end Selective
end
end PrimeWindows.Gap.Frequency
