import BrunLedger

/-! Five different interval estimates. All are checked simultaneously.
The replay replaces the grid by this proved lookup table so evaluating
millions of rows does not re-run the search for every row. -/
namespace PrimeWindows.Brun
open Finset

def lanes : List ℕ := [30,31,32,33,34]

def table : List Line :=
  [⟨94605261916,6386907⟩, ⟨90757122990,12018139⟩,
   ⟨86979313432,23292529⟩, ⟨83517415066,44456649⟩, ⟨80587606526,79824171⟩]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 14000 in
theorem same_table : lines lanes = table := by decide +kernel

def distance (n : ℕ) := best table n

theorem distance_eq (n : ℕ) : distance n = radial lanes n := by
  rw [radial,same_table,distance]

def bills (u v : ℕ) (q : Row) : ℕ × ℕ :=
  let z := distance q.count
  (charge u q.start q.stop q.count z,overcharge v q.start q.stop q.count z)

theorem identical (u v : ℕ) (q : Row) :
    bills u v q = (q.score lanes u, q.upper lanes v) := by
  rw [bills,distance_eq]
  rfl

def add (u v : ℕ) (state : ℕ × ℕ) (q : Row) :=
  let f := bills u v q
  (state.1+f.1,state.2+f.2)

theorem streaming (qs : List Row) (u v : ℕ) (start : ℕ × ℕ) :
    qs.foldl (add u v) start =
      (start.1 + score lanes u qs, start.2 + upper lanes v qs) := by
  induction qs generalizing start with
  | nil => simp [score,upper]
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    simp only [add,identical,score,upper,List.map_cons,List.sum_cons,add_assoc]

#print axioms same_table
#print axioms streaming

end PrimeWindows.Brun
