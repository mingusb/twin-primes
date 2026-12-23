import NextChain

namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Next
variable {A B D S : Finset ℕ} {L N : ℕ}
/-- Bit number d records whether d belongs to the supplied list.
Only the positive differences up to one million are relevant. -/
def decode (code : ℕ) := (Ioc 0 1000000).filter fun d => code.testBit d

theorem certificate {H : Finset ℕ} {code : ℕ} (n : H.card = 34)
    (b : ∀ i ∈ H, i ≤ 1000000)
    (ad : ∀ p ∈ range 35, Nat.Prime p → ∃ r ∈ range p, ∀ i ∈ H, i % p ≠ r)
    (a : ∀ i ∈ H, ∀ j ∈ H, i < j → code.testBit (j-i) = false) :
    Fresh (decode code) 1000000 H := by
  refine ⟨fun i hi => mem_Icc.mpr ⟨Nat.zero_le _,b i hi⟩, n, lift_check H (by rw [n]; exact ad),?_⟩
  rintro ⟨i,m,j,k,l,s⟩
  have z : code.testBit (j-i) = true := (mem_filter.mp s).2
  exact Bool.false_ne_true ((a i m j k l).symm.trans z)

theorem meaning (code d : ℕ) :
    d ∈ decode code ↔ 0 < d ∧ d ≤ 1000000 ∧ code.testBit d = true := by
  rw [decode,mem_filter,mem_Ioc,and_assoc]

#print axioms certificate
#print axioms meaning
end Next

end
end PrimeWindows.Gap.Extract.Modular
