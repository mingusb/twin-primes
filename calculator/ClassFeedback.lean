import ClassMixture
import NextAdaptive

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


open Modular.Next

/-- If the target fails, there is one fixed list of forbidden sizes
against which the fully optimized score eventually falls below every
positive threshold for each assignment of outer profiles. -/
theorem ceiling_if_short {E : ℕ → Prop} (ext : ∀ d, Follows d → E d)
    (poor : Tally E 0 1000000 < 5596) :
    ∃ S : Finset ℕ, S.card < 5596 ∧ (pool S).Nonempty ∧
      ∀ (v : Finset ℕ → Table), ∀ e : ℝ, 0 < e →
      ∀ᶠ x in atTop, ∀ H ∈ pool S, pooledBank fixedTest H x (v H) ≤ e := by
  have h := (size E).trans_lt poor
  refine ⟨known E,h,nonempty h,?_⟩
  intro v e p
  apply (eventually_all_finset _).mpr
  intro H m
  obtain ⟨_,k,b,_⟩ := mem_pool.mp m
  have no : ¬∃ᶠ x in atTop, e < pooledBank fixedTest H x (v H) := by
    intro t
    obtain ⟨i,u,j,w,l,g⟩ := by_bank fixedNarrow k b p t
    exact blocked m ⟨i,u,j,w,l,ext _ g⟩
  exact (not_frequently.mp no).mono (fun _ g => not_lt.mp g)

def flexible (S : Finset ℕ) :=
  ∃ (v : Finset ℕ → Table) (e : ℝ), 0 < e ∧
    ∃ᶠ x in atTop, ∃ H ∈ pool S, e < pooledBank fixedTest H x (v H)

theorem flexible_sizes (p : ∀ S : Finset ℕ, S.card < 5596 → flexible S) :
    5596 ≤ Tally Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 := by
  have r (E : ℕ → Prop) (t : ∀ d, Follows d → E d) :
      5596 ≤ Tally E 0 1000000 := by
    by_contra! a
    obtain ⟨S,k,_,q⟩ := ceiling_if_short t a
    obtain ⟨v,e,g,u⟩ := p S k
    obtain ⟨x,⟨H,h,y⟩,w⟩ := (u.and_eventually (q v e g)).exists
    exact y.not_ge (w H h)
  exact ⟨r _ (fun _ h => h),r _ (fun _ h => after_rate h)⟩

theorem flexible_from_classes (p : ∀ S : Finset ℕ, S.card < 5596 →
    ∃ H ∈ pool S, ∃ v : Table, Mixture fixedTest H v) :
    5596 ≤ Tally Follows 0 1000000 ∧ 5596 ≤ Tally After 0 1000000 := by
  apply flexible_sizes
  intro S k
  obtain ⟨H,m,v,r,h,u⟩ := p S k
  obtain ⟨_,a,b,_⟩ := mem_pool.mp m
  refine ⟨fun _ => v,r*0.00000631105459/2,by positivity,u.mono ?_⟩
  rintro x ⟨R,s,i,l⟩
  refine ⟨H,m,(half_lt_self (show 0 < r*(0.00000631105459:ℝ) by positivity)).trans_le ?_⟩
  apply portions a b s i _ (by norm_num)
  intro j hj
  obtain ⟨o,q⟩ := l j hj
  exact ⟨o,under_either (D:=data H v (fun _ => o)) q⟩
#print axioms ceiling_if_short
#print axioms flexible_sizes
#print axioms flexible_from_classes

end Selective
end
end PrimeWindows.Gap.Frequency
