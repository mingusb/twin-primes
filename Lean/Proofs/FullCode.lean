module
public import StartThreshold

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form Real
namespace FullRoots
variable {H : Finset ℕ} {x p : ℕ} {w z : ℕ → Site H} {i j : ℕ}

/-- Enumerate every choice of at most one coordinate for each prime.
The zero label is not reserved. Only the finite index type matters. -/
abbrev Word (H : Finset ℕ) (x : ℕ) := ↥(allPrimes x) → Site H
def length (H : Finset ℕ) (x : ℕ) := Fintype.card (Word H x)
def read (H : Finset ℕ) (x i p : ℕ) : Site H :=
  if hi : i < length H x then
    if hp : p ∈ allPrimes x then
      (Fintype.equivFin (Word H x)).symm ⟨i,hi⟩ ⟨p,hp⟩
    else none
  else none
def index (x : ℕ) (w : ℕ → Site H) :=
  ((Fintype.equivFin (Word H x)) (fun p => w p.val)).val

theorem decode (w : ℕ → Site H) (hp : p ∈ allPrimes x) :
    read H x (index x w) p = w p := by
  have k : index x w < length H x := (Fintype.equivFin (Word H x) (fun q => w q.val)).isLt
  rw [read,dite_eq_left k,dite_eq_left hp]
  simp [index]

theorem read_unique (a : i < length H x) (b : j < length H x)
    (h : ∀ p ∈ allPrimes x, read H x i p = read H x j p) : i=j := by
  suffices q : (Fintype.equivFin (Word H x)).symm ⟨i,a⟩ =
      (Fintype.equivFin (Word H x)).symm ⟨j,b⟩ from
    congrArg Fin.val ((Fintype.equivFin (Word H x)).symm.injective q)
  funext p
  simpa only [read,dite_eq_left a,dite_eq_left b,dite_eq_left p.property] using h _ p.property

def Allowed (x : ℕ) (w : ℕ → Site H) :=
  axis x w ≤ hiEdge ∧ ∀ p ∈ allPrimes x, w p ≠ none → spanAt x p ≤ 0.14825

theorem allowed_iff (e : ∀ p ∈ allPrimes x, w p = z p) : Allowed x w ↔ Allowed x z := by
  have m : axis x w = axis x z := by
    unfold axis heightOf
    rw [sum_congr rfl fun p h => congrArg (heightAt p) (e p h)]
  unfold Allowed
  rw [m]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun h => by rw [e p h]

def labels (H : Finset ℕ) (x : ℕ) :=
  (range (length H x)).filter (fun i => Allowed x (read H x i))

theorem included (ok : Allowed x w) : index x w ∈ labels H x := by
  exact mem_filter.mpr ⟨mem_range.mpr (Fintype.equivFin (Word H x)
    (fun q => w q.val)).isLt,(allowed_iff fun _ h => decode _ h).mpr ok⟩

def columnAt (x : ℕ) (w : ℕ → Site H) (h : ℕ) :=
  (allPrimes x).filter fun p => plain (w p) = some h
theorem unroll (x : ℕ) (w : ℕ → Site H) (h : ℕ) :
    (num (columnAt x w h)).primeFactors = columnAt x w h :=
  Nat.primeFactors_prod fun _ m => (ends_rough (mem_filter.mp m).1).2.2

theorem free_primes (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Squarefree (num P) := by
  have j := Nat.squarefree_prod_primeFactors (num P)
  rw [show (num P).primeFactors = P from Nat.primeFactors_prod hp] at j
  exact j

def roots (H : Finset ℕ) (x : ℕ) : Roots H x where
  labels := labels H x
  atMark i h := num (columnAt x (read H x i) h)
  free _ _ h _ := free_primes _ fun _ m => (ends_rough (mem_filter.mp m).1).2.2
  cap _ _ _ _ _ hp := by rw [unroll] at hp; exact (ends_rough (mem_filter.mp hp).1).2.1
theorem routes (H : Finset ℕ) (x : ℕ) : Routing (roots H x) (read H x) := by
  intro i _ h _ p
  rw [show (roots H x).atMark i h = num (columnAt x (read H x i) h) from rfl,unroll]
  exact mem_filter

#print axioms routes

end FullRoots
end
end PrimeWindows.Gap.Frequency
