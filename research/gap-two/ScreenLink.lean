import ScreenThreshold

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {X k : ℕ}

def counts (X k i : ℕ) :=
  ((rough X k).filter fun p => cardFactors (p+2)-1 = i).card
def measured (X k : ℕ) (t : ℝ) :=
  ∑ p ∈ rough X k, cos (((cardFactors (p+2)-1:ℕ):ℝ)*t)

theorem all_readings (x : 2 ≤ X) (q : 2 ≤ k) (t : ℝ) :
    readNat (k-1) (counts X k) t = measured X k t := by
  have b : ∀ p ∈ rough X k, cardFactors (p+2)-1 ∈ range (k-1) := by
    intro p i
    have j := degree_bound x (by omega) i
    exact mem_range.mpr (by omega)
  have h := sum_fiberwise_of_maps_to' (g:=fun p => cardFactors (p+2)-1) b
    (fun i => cos (i*t))
  simp only [sum_const,nsmul_eq_mul] at h
  exact h

theorem count_sum (x : 2 ≤ X) (q : 2 ≤ k) :
    ∑ i ∈ range (k-1), counts X k i = (rough X k).card := by
  have h := all_readings x q 0
  simp [readNat,cosRead,measured] at h
  exact_mod_cast h

theorem first_bin (t : ((rough X k).filter fun p => (p+2).Prime) = Soft.twins X) :
    counts X k 0 = (Soft.twins X).card := by
  rw [counts,←t]
  congr 1
  ext p
  have v := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
  rw [mem_filter,mem_filter,←cardFactors_eq_one_iff_prime]
  exact and_congr_right (fun _ => by omega)

theorem twin_decode (x : 2 ≤ X) (q : 2 ≤ k)
    (t : ((rough X k).filter fun p => (p+2).Prime) = Soft.twins X)
    (v : ℝ → ℝ)
    (b : ∀ j < Nat.clog 2 (k-1), ∀ a < 2^j,
      |v (theta (2*(2^j)) (2*a+1)) - measured X k (theta (2*(2^j)) (2*a+1))| < 1) :
    decode (k-1) (rough X k).card v = (Soft.twins X).card := by
  rw [←first_bin t]
  refine decode_correct (counts X k) (by omega) (count_sum x q).symm ?_
  simp_rw [all_readings x q]
  exact b

#print axioms all_readings
#print axioms count_sum
#print axioms first_bin
#print axioms twin_decode
end
end GapTwo.Screen
