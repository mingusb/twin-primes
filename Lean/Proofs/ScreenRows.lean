module
public import ScreenPanel

@[expose] public section


namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

def mask (K : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) := ∑ k ∈ K, if k ∣ n then w k else 0
def center (K : Finset ℕ) (w : ℕ → ℝ) := ∑ k ∈ K, w k * (k.totient:ℝ)⁻¹
def localSum (Q D p : ℕ) := ∑ d ∈ outer Q D, if d ∣ p+2 then entry d p else 0
def actual (Q D X : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ primes X, localSum Q D p * mask K w (p+2)
def expected (Q D X : ℕ) := ∑ d ∈ outer Q D, (moebius d:ℝ) *
  ((d.totient:ℝ)⁻¹ * ∑ p ∈ primes X, shareOf d p)

variable {Q D X : ℕ} {K : Finset ℕ} {w : ℕ → ℝ}

theorem expand (s : K ⊆ Q.divisors) (w : ℕ → ℝ) (D p : ℕ) :
    localSum Q D p * mask K w (p+2) =
     ∑ d ∈ outer Q D, ∑ k ∈ K, ((moebius d:ℝ)* w k) *
       (shareOf d p * if d*k ∣ p+2 then 1 else 0) := by
  rw [localSum,mask,sum_mul]
  refine sum_congr rfl fun d i => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k j => ?_
  have c := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (s j)).1 (mem_filter.mp i).2
  have e : d*k ∣ p+2 ↔ d ∣ p+2 ∧ k ∣ p+2 :=
    ⟨fun v => ⟨(dvd_mul_right _ _).trans v,(dvd_mul_left _ _).trans v⟩,
      fun h => c.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [e,entry]
  by_cases a : d ∣ p+2 <;> by_cases b : k ∣ p+2 <;> simp [a,b]
  ring

theorem difference (s : K ⊆ Q.divisors) (w : ℕ → ℝ) (D X : ℕ) :
    actual Q D X K w - expected Q D X * center K w =
      ∑ d ∈ outer Q D, ∑ k ∈ K, ((moebius d:ℝ)*w k) * errorAt (shareOf d) X (d*k) := by
  rw [actual,sum_congr rfl (fun p _ => expand s w D p),sum_comm,expected,center,
    sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun d m => ?_
  rw [sum_comm,Finset.mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun k i => ?_
  have c := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (s i)).1 (mem_filter.mp m).2
  simp only [errorAt,deviation,Nat.totient_mul c,Nat.cast_mul,mul_inv,mul_sub,
    sum_sub_distrib,←Finset.sum_mul]
  rw [←Finset.mul_sum]
  ring


end
end GapTwo.Screen
