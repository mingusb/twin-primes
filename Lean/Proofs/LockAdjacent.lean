module
public import LockVoids

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

variable {A B C D : Finset ℕ} {j : Z} {N U T h k : ℕ}

theorem aim (len : A.card = 89) (a : ∀ i, mass A i ≤ 13) (j : Z) (nz : j ≠ 0) :
    ∃ s t : Z, voids A s t ∧ (s+j-t ≠ -j) ∧ (s+j+j-t ≠ -j) := by
  obtain ⟨s,t,u⟩ := missing len a
  have g : ∀ i x y : Z, i ≠ 0 →
      ((x+i-y ≠ -i) ∧ (x+i+i-y ≠ -i)) ∨
      ((y+i-x ≠ -i) ∧ (y+i+i-x ≠ -i)) := by decide +kernel
  rcases g j s t nz with h|k
  · exact ⟨s,t,u,h⟩
  exact ⟨t,s,fun i => by rw [add_right_comm]; exact u i,k⟩

theorem two_voids (tD : D.card = 5596) (z : 0 ∈ D)
    (len : A.card = 89) (a : ∀ i, mass A i ≤ 13) (hk : 900 ≤ k) (kk : k ≤ 916)
    (r : mass D (-j)+2641 < 3*k) (f : ∀ i, i ≠ -j → k ≤ mass D i)
    (p : let C := range (7*71428) \ sums A D
         ∀ i ∈ C, ∀ w ∈ C, i < w → w-i ∈ D) : False := by
  let C := range (7*71428) \ sums A D
  by_cases e : j=0
  · subst j
    obtain ⟨s,t,u⟩ := missing len a
    have w : ∃ i : Z, i-s ≠ -0 ∧ i-t ≠ -0 :=
      (show ∀ x y : Z, ∃ i : Z, i-x ≠ -0 ∧ i-y ≠ -0 from by decide +kernel) s t
    obtain ⟨i,l,m⟩ := w
    have h : mass D (i-s)+mass D (i-t) ≤ mass C i + 1320 :=
      residual_pair (s:=s) (t:=t) u tD i
    have q := alone (C:=C) z p i
    have g := f _ l
    have b := f _ m
    rw [neg_zero] at r
    omega
  obtain ⟨s,t,u,q,w⟩ := aim len a j e
  have m : j ≠ -j ∧ j+j ≠ -j :=
    (show ∀ i : Z, i ≠ 0 → i ≠ -i ∧ i+i ≠ -i from by decide +kernel) j e
  have x : mass D (s+j-s)+mass D (s+j-t) ≤ mass C (s+j)+1320 :=
    residual_pair u tD _
  have y : mass D (s+j+j-s)+mass D (s+j+j-t) ≤ mass C (s+j+j)+1320 :=
    residual_pair u tD _
  rw [add_sub_cancel_left] at x
  rw [show s+j+j-s=j+j by abel] at y
  have g := f _ q
  have l := f _ w
  have w₁ := f _ m.1
  have w₂ := f _ m.2
  have b := adjacent (C:=C) z p (show 0 < mass C (s+j+j) by omega) (show 0 < mass C (s+j) by omega)
  rw [add_sub_cancel_left,show s+j-(s+j+j) = -j by abel] at b
  omega
#print axioms two_voids

end Last

end
end PrimeWindows.Gap.Extract.Modular
