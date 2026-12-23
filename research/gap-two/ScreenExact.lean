import ScreenCost

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

def mu (n : ℕ) : ℝ := moebius n
def admitted (Q X : ℕ) := (primes X).filter fun p => (p+2).Coprime Q
def debit (Q D X : ℕ) := ∑ p ∈ admitted Q X, charge D p
def extra (Q X : ℕ) := ∑ p ∈ admitted Q X with ¬(p+2).Prime, yieldAt p
def benchmark (Q D X : ℕ) := expected Q D X * center Q.divisors mu
def balance (Q D X : ℕ) := benchmark Q D X - debit Q D X

variable {p Q D X : ℕ}

theorem mu_bound (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu
  exact_mod_cast abs_moebius_le_one (n:=k)

theorem sieve {n : ℕ} (o : 0 < Q) (n₀ : 0 < n) :
    mask Q.divisors mu n = if n.Coprime Q then 1 else 0 := by
  have h : (Q.divisors.filter (· ∣ n)) = (n.gcd Q).divisors := by
    ext k
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have b := (Nat.gcd_pos_of_pos_right n o).ne'
    simp [o.ne',b,and_comm]
  rw [mask,←sum_filter,h]
  by_cases i : n.Coprime Q
  · rw [if_pos i,i.gcd_eq_one]
    simp [mu]
  rw [if_neg i]
  have a := Nat.gcd_pos_of_pos_left Q n₀
  have b := mt Nat.coprime_iff_gcd_eq_one.mpr i
  exact zero_mass (by omega)

theorem local_actual (D : ℕ) (o : Odd (p+2)) (h : (p+2).Coprime Q) :
    localSum Q D p = smallPart D p := by
  have j : ((outer Q D).filter (· ∣ p+2)) =
      ((p+2).divisors.filter fun d => d ≤ D) := by
    ext d
    rw [mem_filter,mem_filter,outer,mem_filter,odds_iff,Nat.mem_divisors]
    exact ⟨fun a => ⟨⟨a.2,o.pos.ne'⟩,a.1.1.2.1⟩,
      fun a => ⟨⟨⟨(o.of_dvd_nat a.1.1).pos,a.2,o.of_dvd_nat a.1.1⟩,
        Nat.Coprime.of_dvd_left a.1.1 h⟩,a.1.1⟩⟩
  rw [localSum,←sum_filter,j,smallPart]

theorem small_eq (x : 2 ≤ X) (u : 0 < Q) (D : ℕ) :
    actual Q D X Q.divisors mu = ∑ p ∈ admitted Q X, smallPart D p := by
  rw [actual,admitted,sum_filter]
  refine sum_congr rfl fun p m => ?_
  rw [sieve u (by omega)]
  obtain ⟨a,t⟩ := mem_filter.mp m
  have b := (mem_Ioc.mp a).1
  split
  next w =>
    rw [mul_one]
    exact local_actual D ((t.odd_of_ne_two (by omega)).add_even (by decide)) w
  · rw [mul_zero]

theorem keep_primes (u : 0 < Q) (v : Q ≤ X) :
    ((admitted Q X).filter fun p => (p+2).Prime) = Soft.twins X := by
  ext p
  rw [admitted,Soft.twins,mem_filter,mem_filter,mem_filter]
  refine ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,?_⟩,a.2⟩⟩
  have t := (mem_Ioc.mp (mem_filter.mp a.1).1).1
  exact a.2.coprime_iff_not_dvd.mpr fun k => (by omega : ¬p+2 ≤ Q) (Nat.le_of_dvd u k)

#print axioms sieve
#print axioms small_eq
#print axioms keep_primes
end
end GapTwo.Screen
