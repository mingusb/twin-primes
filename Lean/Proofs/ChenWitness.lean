module
public import ChenExact
public import Mathlib.Tactic.Primality

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

namespace Saving
abbrev x : ℕ := 7204993363
abbrev p : ℕ := 7204993361
def six : Finset ℕ := {17,19,23,29,53,631}
theorem prime : p.Prime := by
  unfold p
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2,5,90062417] },
    .lucas { root := 3, primeFactors := [2,173,32537] },
    .lucas { root := 3, primeFactors := [2,7,83] }])
theorem product : ∏ q ∈ six, q = p+2 := by norm_num [six]
theorem roots : fac p = six := by
  unfold fac
  rw [← product]
  exact Nat.primeFactors_prod (by norm_num [six])
theorem member : p ∈ supp x := by
  have sq := Nat.squarefree_prod_primeFactors (p+2)
  rw [show (p+2).primeFactors = six from roots,product] at sq
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨by norm_num [p,x],prime⟩,by decide,sq,?_⟩
  rw [clean,roots]
  norm_num [six,x]
theorem first : smalls x p = {17,19,23} := by
  rw [exact_small (by decide),roots]
  decide +kernel
theorem second : middle x p = {29,53,631} := by
  rw [exact_mid (by decide),roots]
  decide +kernel
theorem third : j x p = 0 := by
  rw [j,singles_at member,show (p+2).primeFactors = six from roots]
  decide +kernel
theorem marks : eligible x p 29 = 3 ∧ eligible x p 53 = 3 ∧ eligible x p 631 = 0 := by
  rw [exact_count (by decide) (by decide),exact_count (by decide) (by decide),
      exact_count (by decide) (by decide),first]
  decide +kernel
theorem strict :
    p ∈ supp x ∧ k x p = 3 ∧ j x p = 0 ∧ positive x p = 2 ∧
    deficit x p = 2 ∧ residual x p = 0 := by
  refine ⟨member,by norm_num [k,first],third,?_⟩
  obtain ⟨a,b,c⟩ := marks
  norm_num [residual,positive,deficit,balance,third,second,a,b,c]

end Saving

end
end Calculator.ChenCharge
