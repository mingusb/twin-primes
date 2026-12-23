module
public import CyclicCover

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
abbrev Z := ZMod 7
def mass (A : Finset ℕ) (r : Z) := (A.filter fun a : ℕ => (a:Z)=r).card
def act (A : Finset ℕ) (f : Z → ℕ) (t : Z) := ∑ a ∈ A, f (t-a)
def ways (A D : Finset ℕ) := act A (mass D)

theorem total (A : Finset ℕ) : ∑ r, mass A r = A.card :=
  Cyclic.total (p:=7) A
theorem reverse (f : Z → ℕ) (t : Z) : ∑ r, f (t-r) = ∑ r, f r :=
  Cyclic.reverse (p:=7) f t
theorem partition (A : Finset ℕ) (f : Z → ℕ) (t : Z) :
    act A f t = ∑ r, mass A r * f (t-r) :=
  Cyclic.partition (p:=7) A f t
theorem counts (A D : Finset ℕ) : ∑ r, ways A D r = A.card*D.card :=
  Cyclic.counts (p:=7) A D
theorem commute (A B D : Finset ℕ) (r : Z) :
    act B (ways A D) r = act A (ways B D) r :=
  Cyclic.commute (p:=7) A B D r
theorem particles (A D : Finset ℕ) (r : Z) :
    mass (sums A D) r ≤ ways A D r :=
  Cyclic.particles (p:=7) A D r
theorem lower {A D : Finset ℕ} {N : ℕ} {r : Z}
    (h : ∀ x ∈ range (7*N), (x:Z)=r → x ∈ sums A D) : N ≤ ways A D r :=
  Cyclic.lower h

end
end PrimeWindows.Gap.Extract.Modular
