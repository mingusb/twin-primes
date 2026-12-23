module
public import GapRoster

@[expose] public section


/-! Apply the same table to distinct products of primes. The sums
include collisions between two marked offsets modulo a new prime. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace JointCRT
open Bare

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

theorem total73 : total {73} patterns = 820 := by decide +kernel

theorem total31 : total {17,19,23,29,31} patterns = 1836 := by decide +kernel

theorem fixed73 (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) :
    ∃ k, ∀ x ≥ k, 820 ≤ ((starts m x).image (fun n => n%2192190)).card := by
  have h := together src no pos (S := small) (P := {73})
    (by decide +kernel) (by decide +kernel) all_fit distinct
  rwa [total73,show modulus (small ∪ {73}) = 2192190 by decide +kernel] at h

theorem fixed31 (src : LocalScores) (no : ¬RecursWithin 154)
    {m : ℕ} (pos : 0 < m) :
    ∃ k, ∀ x ≥ k, 1836 ≤ ((starts m x).image (fun n => n%200560490130)).card := by
  have h := together src no pos (S := small) (P := {17,19,23,29,31})
    (by decide +kernel) (by decide +kernel) all_fit distinct
  rwa [total31,show modulus (small ∪ {17,19,23,29,31}) = 200560490130 by decide +kernel] at h

#print axioms fixed73
#print axioms fixed31
end JointCRT

end
end PrimeWindows.Gap.Progression
