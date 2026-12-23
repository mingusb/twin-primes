import WheelGrid

/-! A short schedule. Each pair contains a modulus and an index shift.
The proof checks the integers directly in the kernel. -/
namespace PrimeWindows.Brun
open Finset

def schedule : List (ℕ × ℕ) :=
  [(397,9),(389,9),(383,9),(379,9),(373,9),(367,9),(359,8),(353,8),
   (349,8),(347,8),(337,8),(331,8),(317,8),(313,8),(311,8),(307,8),
   (293,8),(283,8),(281,8),(277,8),(271,8),(269,8),(263,8),(257,8),
   (251,8),(241,8),(239,8),(233,8),(229,8),(227,8),(223,8),(211,8),
   (199,8),(197,8),(193,8),(191,8),(181,7),(179,7),(173,7),(167,7),
   (163,7),(157,7),(151,7),(149,7),(139,7),(137,7),(131,7),(127,7),
   (113,7),(109,7),(107,7),(103,7),(101,7),(97,7),(89,6),(83,6),
   (79,6),(73,6),(71,6),(67,6),(61,6),(59,6),(53,6),(47,6),
   (43,5),(41,5),(37,5),(31,5),(29,5),(23,5),(19,4),(17,4),
   (13,4),(11,3),(7,3),(5,2)]

def primes := mods schedule

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem good_schedule : free schedule = true := by decide +kernel
theorem by_six : Fits primes 6 := by
  constructor
  · decide
  · unfold primes
    decide +kernel

def pick (k : ℕ) := (get (grid 34 schedule) k).upper

theorem certified (k : ℕ) : High primes (pick k) :=
  (atIndex (verified good_schedule 34) k).1

theorem numeric : 71*(pick 33).rate ≤ 6*D ∧ (pick 33).cost ≤ 45000000 := by
  decide +kernel

#print axioms good_schedule
#print axioms numeric

end PrimeWindows.Brun
