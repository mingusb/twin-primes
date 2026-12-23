import NeighborTarget

/-! Executable comparison. The array stores the screening result at each
integer once. The proof relates array lookups, the reported counts and
the final Boolean directly to the mathematical definitions. -/
namespace ShiftTransfer

def both (b : ℕ) := cheap b [2,3]
end ShiftTransfer

namespace Near
open Finset SieveKit ShiftTransfer

def flags (j : ℕ) (s : Screen) : Array Bool :=
  Array.ofFn fun i : Fin (2^j+1) =>
    decide (start j < i.val ∧ i.val%2 = 1) && s.keep i.val

def get (a : Array Bool) (p : ℕ) := a[p]?.getD false

theorem lookup (j p : ℕ) (s : Screen) :
    get (flags j s) p = true ↔ p ∈ sample j s := by
  simp only [get,flags,Array.getElem?_ofFn,sample,mem_filter,mem_Ioc]
  split <;> simp <;> grind

def materialize (j : ℕ) (s : Screen) : Array Bool × Finset ℕ :=
  let a := flags j s
  (a, (range a.size).filter fun p => get a p)

def readout (a : Array Bool × Finset ℕ) (i : ℕ) :=
  (a.2.filter fun p => get a.1 (p+2*i)).card

theorem readout_eq (j i : ℕ) (s : Screen) :
    readout (materialize j s) i = (hits (sample j s) i).card := by
  have base : ((range (flags j s).size).filter fun p => get (flags j s) p) = sample j s := by
    ext p
    rw [mem_filter,mem_range,lookup]
    have len : (flags j s).size = 2^j+1 := Array.size_ofFn
    rw [len]
    exact ⟨And.right,fun hp => ⟨Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hp).1).2,hp⟩⟩
  simp only [readout,materialize,base]
  exact congrArg card (filter_congr fun p _ => lookup j (p+2*i) s)

def measure (j : ℕ) (s : Screen) : ℕ × ℕ :=
  let a := materialize j s
  (readout a 1, ∑ i ∈ (shifts j).erase 1, readout a i)

def run (j c d : ℕ) (s : Screen) : Bool :=
  let r := measure j s
  decide (r.2 ≤ (4*j-1)*c*j^d*r.1)

theorem measure_eq (j : ℕ) (s : Screen) :
    measure j s = ((hits (sample j s) 1).card,nearby j (sample j s)) := by
  simp [measure,nearby,readout_eq]

theorem run_iff (j c d : ℕ) (s : Screen) :
    run j c d s = true ↔ compare j c d s := by
  simp [run,measure_eq,compare]

theorem from_run (c d : ℕ)
    (h : ∀ B : ℕ, ∃ j ≥ B, ∃ b : ℕ, 2^j < (b+1)^3 ∧
      run j c d (both b) = true) : PaperLib.Nat.TwinPrimeConjecture := by
  apply from_relative c d
  intro B
  obtain ⟨j,hj,b,ok,hit⟩ := h B
  exact ⟨j,hj,b,ok,(run_iff j c d _).mp hit⟩

#print axioms measure_eq
#print axioms run_iff
#print axioms from_run
end Near
