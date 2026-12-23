import MirrorAbel

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

def shareOf (d p : ℕ) : ℝ := 1 - log d / log ((p+2:ℕ):ℝ)
def entry (d p : ℕ) : ℝ := (moebius d:ℝ) * shareOf d p
def smallPart (D p : ℕ) := ∑ d ∈ (p+2).divisors with d ≤ D, entry d p
def charge (D p : ℕ) := ∑ d ∈ (p+2).divisors with D < d ∧ d < p+2, -entry d p
def yieldAt (p : ℕ) := vonMangoldt (p+2) / log ((p+2:ℕ):ℝ)

theorem log_near (p : ℕ) : 0 < log ((p+2:ℕ):ℝ) :=
  log_pos (Nat.one_lt_cast.mpr (by omega))

theorem no_endpoint (p : ℕ) : entry (p+2) p = 0 := by
  rw [entry,shareOf,div_self (log_near p).ne',sub_self,mul_zero]

theorem all_divisors (p : ℕ) : ∑ d ∈ (p+2).divisors, entry d p = yieldAt p := by
  have h := sum_moebius_mul_log_eq (n := p+2)
  simp only [ArithmeticFunction.log_apply] at h
  simp only [entry,shareOf,mul_sub,mul_one,←mul_div_assoc,sum_sub_distrib,←sum_div,
    zero_mass (by omega : 1 < p+2),h,yieldAt]
  ring

theorem divide (D p : ℕ) : smallPart D p - charge D p = yieldAt p := by
  have a : charge D p = -∑ d ∈ (p+2).divisors with ¬d ≤ D, entry d p := by
    rw [charge,sum_neg_distrib]
    congr 1
    apply sum_subset
    · exact fun d m => mem_filter.mpr ⟨(mem_filter.mp m).1,
        not_le.mpr (mem_filter.mp m).2.1⟩
    intro d m t
    obtain ⟨i,r⟩ := mem_filter.mp m
    have w := Nat.le_of_dvd (by omega : 0 < p+2) (Nat.mem_divisors.mp i).1
    have z : d = p+2 := eq_of_le_of_not_lt w fun f => t
      (mem_filter.mpr ⟨i,lt_of_not_ge r,f⟩)
    rw [z,no_endpoint]
  rw [smallPart,a,sub_neg_eq_add,sum_filter_add_sum_filter_not,all_divisors]

theorem no_charge {p D : ℕ} (h : (p+2).Prime) (l : 1 ≤ D) :
    charge D p = 0 := by
  apply sum_eq_zero
  intro d m
  obtain ⟨i,r,t⟩ := mem_filter.mp m
  have e := (h.dvd_iff_eq (by omega : d ≠ 1)).mp (Nat.mem_divisors.mp i).1
  omega

theorem prime_payout {p : ℕ} (h : (p+2).Prime) : yieldAt p = 1 := by
  rw [yieldAt,vonMangoldt_apply_prime h,div_self (log_near p).ne']

theorem power_payout {p q k : ℕ} (h : q.Prime) (l : 1 ≤ k) (e : p+2 = q^k) :
    yieldAt p = 1 / (k:ℝ) := by
  have w := log_pos (Nat.one_lt_cast.mpr h.one_lt : (1:ℝ) < q)
  rw [yieldAt,e,vonMangoldt_apply_pow (by omega : k ≠ 0),vonMangoldt_apply_prime h,
    Nat.cast_pow,log_pow]
  field_simp

#print axioms divide
#print axioms no_charge
#print axioms prime_payout
#print axioms power_payout
end
end GapTwo.Mirror
