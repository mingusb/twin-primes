module
public import ClassRows
public import NextChain

@[expose] public section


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

/-- The test only ranges over the patterns in a finite box. -/
def pool (S : Finset ℕ) := (Icc 0 1000000).powerset.filter (Fresh S 1000000)
theorem mem_pool {S H : Finset ℕ} : H ∈ pool S ↔ Fresh S 1000000 H :=
  ⟨fun t => (mem_filter.mp t).2, fun t => mem_filter.mpr ⟨mem_powerset.mpr t.1,t⟩⟩

theorem nonempty {S : Finset ℕ} (k : S.card < 5596) : (pool S).Nonempty :=
  (million S k).imp fun _ a => mem_pool.mpr a

theorem one (n : H.card=34) (a : Admissible H) (z : Enough H) : Meets Follows H := by
  obtain ⟨v,o,e,p,t⟩ := z
  exact holds fixedNarrow n a (outer_valid H v o) p t

def known (E : ℕ → Prop) := (Ioc 0 1000000).filter E
theorem size (E : ℕ → Prop) : (known E).card = Tally E 0 1000000 := by
  simp [known,Tally]

theorem blocked {E : ℕ → Prop} (a : H ∈ pool (known E)) : ¬ Meets E H := by
  obtain ⟨u,_,_,q⟩ := mem_pool.mp a
  rintro ⟨i,m,j,l,r,g⟩
  apply q
  have z := (mem_Icc.mp (u l)).2
  exact ⟨i,m,j,l,r,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,g⟩⟩

theorem zero {E : ℕ → Prop} (ext : ∀ d, Follows d → E d)
    (a : H ∈ pool (known E)) : ¬Enough H := by
  intro u
  obtain ⟨_,k,b,_⟩ := mem_pool.mp a
  obtain ⟨i,m,j,l,r,g⟩ := one k b u
  exact blocked a ⟨i,m,j,l,r,ext _ g⟩

/-- The same finite list defeats *all* avoiding patterns at once if the
target is false. Fixing one candidate table and schedule per pattern,
even the best useful score in this pool is then eventually small. -/
theorem obstruction {E : ℕ → Prop} (ext : ∀ d, Follows d → E d)
    (poor : Tally E 0 1000000 < 5596) :
    ∃ S : Finset ℕ, S.card < 5596 ∧ (pool S).Nonempty ∧
      (∀ H ∈ pool S, ¬Enough H) ∧
      ∀ (v : Finset ℕ → Table) (o : Finset ℕ → ℕ → Other), ∀ e : ℝ, 0 < e →
      ∀ᶠ x in atTop, ∀ H ∈ pool S, useful fixedTest (data H (v H) (o H) x) ≤ e := by
  have h := (size E).trans_lt poor
  refine ⟨known E,h,nonempty h,fun _ m => zero ext m,?_⟩
  intro v o e p
  apply (eventually_all_finset _).mpr
  intro H m
  exact (not_frequently.mp (fun t => zero ext m ⟨v H,o H,e,p,t⟩)).mono
    (fun _ h => not_lt.mp h)


end Selective
end
end PrimeWindows.Gap.Frequency
