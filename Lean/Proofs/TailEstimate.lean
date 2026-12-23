module
public import TailFinite

@[expose] public section


namespace GapTwo.Tail
open Strip Strip.Survivor Finset Classical Filter Real
open scoped Topology
noncomputable section

variable {P S : Finset ℕ} {X : ℕ}

theorem factors (h : Good P) : (modulus P).primeFactors = P :=
  Nat.primeFactors_prod (fun q m => (h q m).2)

theorem positive (h : Good P) : 0 < modulus P :=
  prod_pos (fun q m => (h q m).2.pos)

theorem odd_number (h : Good P) : Odd (modulus P) := by
  apply Nat.coprime_two_left.mp
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro dv
  have a : 2 ∈ (modulus P).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,(positive h).ne'⟩
  rw [factors h] at a
  exact (by decide : ¬3 ≤ (2:ℕ)) (h _ a).1

theorem distinct (h : Good P) : Set.InjOn modulus ↑P.powerset := by
  intro s i t j k
  exact (factors (h.sub (mem_powerset.mp i))).symm.trans
    ((congrArg Nat.primeFactors k).trans (factors (h.sub (mem_powerset.mp j))))






end
end GapTwo.Tail
