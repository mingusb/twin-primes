module
public import MirrorWorksheet

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

/-- The sign can change even with one cutoff and one interval. -/
theorem examples :
    charge 7 101 = 0 ∧ charge 7 103 = -1 ∧
    charge 7 131 = log 7 / log 133 ∧
    charge 7 167 = 1/2 ∧ yieldAt 167 = 1/2 := by
  have f {q r : ℕ} (p : q.Prime) (t : r.Prime) (c : q.gcd r = 1) :
      moebius (q*r) = 1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime c,moebius_apply_prime p,moebius_apply_prime t]
    norm_num
  have a : moebius 15 = 1 := f (q:=3) (r:=5) (by decide) (by decide) (by decide)
  have b : moebius 21 = 1 := f (q:=3) (r:=7) (by decide) (by decide) (by decide)
  have c : moebius 35 = 1 := f (q:=5) (r:=7) (by decide) (by decide) (by decide)
  refine ⟨no_charge (by decide) (by decide),?_,?_,?_,?_⟩
  · rw [charge,show ((103+2:ℕ).divisors.filter (fun d => 7 < d ∧ d < 103+2)) =
        {15,21,35} by decide]
    have h := log_near 103
    have t : log 15 + log 21 + log 35 = 2*log 105 := by
      rw [←log_mul (by norm_num) (by norm_num),←log_mul (by norm_num) (by norm_num),
        show (2:ℝ) = ↑(2:ℕ) by norm_num,←log_pow]
      norm_num
    norm_num [entry,shareOf,a,b,c] at h ⊢
    field_simp
    linarith only [t]
  · rw [charge,show ((131+2:ℕ).divisors.filter (fun d => 7 < d ∧ d < 131+2)) =
        {19} by decide]
    have h := log_near 131
    have t : log 7 + log 19 = log 133 := by
      rw [←log_mul (by norm_num) (by norm_num)];norm_num
    norm_num [entry,shareOf,moebius_apply_prime (by decide : Nat.Prime 19)] at h ⊢
    field_simp
    linarith only [t]
  · rw [charge,show ((167+2:ℕ).divisors.filter (fun d => 7 < d ∧ d < 167+2)) =
        {13} by decide]
    have h := log_near 167
    have t : 2 * log 13 = log 169 := by
      rw [two_mul,←log_mul (by norm_num) (by norm_num)];norm_num
    norm_num [entry,shareOf,moebius_apply_prime (by decide : Nat.Prime 13)] at h ⊢
    field_simp
    linarith only [t]
  · simpa using power_payout (p:=167) (q:=13) (k:=2) (by decide) (by decide) (by decide)


end
end GapTwo.Mirror
