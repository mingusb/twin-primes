import ClassChoose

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

def Good (φ : Test) (d : Data H x) (i : ℕ) : Prop :=
  (0.9553671275858655 - Bare.ε ≤ Erase.charge φ (fun _ => i) d ∧
    avg x φ (fun _ => i) d.W ≤ 0.95536081653125 + Bare.ε) ∨
  (∃ s : Schur.Losses, Moments d φ (fun _ => i) s ∧
    adjusted s ≤ Erase.charge φ (fun _ => i) d)

theorem under_joint {i : ℕ} {s : Schur.Losses}
    (m : Moments (D x) φ (fun _ => i) s)
    (v : adjusted s ≤ Erase.charge φ (fun _ => i) (D x)) :
    0.00002488801252 ≤ score φ (D x) i := by
  obtain ⟨z,_,_,k⟩ := enclosure s
  have u := (costs m).2.trans k
  apply lower D x i (w:=TrialBounds.changed (D x)) (fun n => min_le_right _ _)
  linarith only [u,z.trans v]

theorem under_either {i : ℕ} (u : Good φ (D x) i) :
    0.00000631105459 ≤ score φ (D x) i := by
  rcases u with ⟨a,b⟩|⟨s,m,t⟩
  · apply lower D x i (w:=(D x).W) (fun n => min_le_left _ _)
    unfold Bare.ε at a b
    linarith only [a,b]
  exact (show (0.00000631105459:ℝ) ≤ 0.00002488801252 by norm_num).trans (under_joint m t)

def Portion (φ : Test) (D : ∀ t, Data H t) :=
  ∃ r : ℝ, 0 < r ∧ ∃ᶠ x in atTop, ∃ S ⊆ samples H x,
    r*(samples H x).card ≤ (S.card:ℝ) ∧ ∀ i ∈ S, Good φ (D x) i

theorem obtain_pair (narrow : Narrow φ) (size : H.card=34) (adm : Admissible H)
    (v : RegularV D) (g : Portion φ D) : Meets Follows H := by
  obtain ⟨r,p,t⟩ := g
  apply frequent narrow size adm v p (show (0:ℝ) < 0.00000631105459 by norm_num)
  apply t.mono
  rintro x ⟨S,b,c,i⟩
  exact ⟨S,b,c,fun j hj => under_either (i j hj)⟩

theorem full_grants (adm : Admissible H) (u : Primary φ D) : Portion φ D := by
  have k := uniform_index grows (available adm) (fun x i =>
    0.9553671275858655 - Bare.ε ≤ Erase.charge φ (fun _ => i) (D x) ∧
    avg x φ (fun _ => i) (D x).W ≤ 0.95536081653125 + Bare.ε) u
  refine ⟨1, by norm_num, Eventually.frequently ?_⟩
  filter_upwards [k] with x h
  exact ⟨samples H x,Subset.rfl,by simp,fun i hi => Or.inl (h i hi)⟩

theorem common_grants (u : Common φ D) : Portion φ D := by
  obtain ⟨z,w,m,h,t,r⟩ := u
  have p : 0 < TrialBounds.tol/8 := by unfold TrialBounds.tol; positivity
  refine ⟨1, by norm_num, Eventually.frequently ?_⟩
  filter_upwards [uniform_compare φ z _ p,w,t _ p,r] with x i j k g
  refine ⟨samples H x,Subset.rfl,by simp,?_⟩
  intro a ha
  exact Or.inr ⟨_,recover_moments (i _) (TrialBounds.first (j a ha)) k,g a ha⟩

#print axioms under_joint
#print axioms obtain_pair
#print axioms full_grants
#print axioms common_grants
end Selective

end
end PrimeWindows.Gap.Frequency
