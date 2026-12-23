import ScreenExact

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {Q D X : ℕ}

theorem identity (x : 2 ≤ X) (u : 0 < Q) (v : Q ≤ X) (D : ℕ) :
    actual Q D X Q.divisors mu - debit Q D X = (Soft.twins X).card + extra Q X := by
  rw [small_eq x u,debit,←sum_sub_distrib,sum_congr rfl (fun p _ => divide D p),
    ←sum_filter_add_sum_filter_not (admitted Q X) (fun p => (p+2).Prime),keep_primes u v,
    sum_congr (g := fun _ => (1:ℝ)) (s₂ := Soft.twins X) rfl
      (fun _ m => prime_payout (mem_filter.mp m).2),sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem extras (Q X : ℕ) : 0 ≤ extra Q X ∧ extra Q X ≤ reserve X := by
  have b (p : ℕ) : 0 ≤ yieldAt p := div_nonneg vonMangoldt_nonneg (log_near p).le
  exact ⟨sum_nonneg fun p _ => b p,
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      (fun p _ _ => b p)⟩

theorem precision {θ ε : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Q D : ℕ, Odd Q → 1 ≤ D →
      ((D*Q:ℕ):ℝ) ≤ (X:ℝ)^θ →
      (log X)^j * |balance Q D X - (Soft.twins X).card| ≤ ε * forecast X := by
  filter_upwards [joint t s j (half_pos e),overpayment j (half_pos e),eventually_ge_atTop 2]
    with X a g x Q D o h cut
  have b := a Q D Q o cut Q.divisors (by exact subset_rfl)
    (fun _ i => Nat.le_of_dvd o.pos (Nat.mem_divisors.mp i).1) mu (fun k _ => mu_bound k)
  have u : Q ≤ X := (Nat.le_mul_of_pos_left Q h).trans (Nat.cast_le.mp (cut.trans
    (rpow_le_self_of_one_le (Nat.one_le_cast.mpr (by omega)) (by linarith))))
  have r : balance Q D X - (Soft.twins X).card =
      -(actual Q D X Q.divisors mu - expected Q D X * center Q.divisors mu) + extra Q X := by
    rw [balance,benchmark]
    linarith only [identity x o.pos u D]
  rw [r]
  have l := pow_nonneg (log_natCast_nonneg X) j
  have k := abs_add_le (-(actual Q D X Q.divisors mu - expected Q D X * center Q.divisors mu))
    (extra Q X)
  rw [abs_neg,abs_of_nonneg (extras Q X).1] at k
  linarith only [mul_le_mul_of_nonneg_left k l,
    mul_le_mul_of_nonneg_left (extras Q X).2 l,g,b]

theorem removed {θ ε : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Q D : ℕ, Odd Q → 1 ≤ D →
      ((D*Q:ℕ):ℝ) ≤ (X:ℝ)^θ →
      (log X)^j * |(longBill D X - debit Q D X) - (funds D X - benchmark Q D X)|
        ≤ ε * forecast X := by
  filter_upwards [precision t s j (half_pos e),Mirror.below t s j (half_pos e)]
    with X a b Q D o h cut
  have l := a Q D o h cut
  have g := b D ((Nat.cast_le.mpr (Nat.le_mul_of_pos_right D o.pos)).trans cut)
  have w := abs_sub_le (balance Q D X) (↑(Soft.twins X).card) (surplus D X)
  rw [abs_sub_comm (↑(Soft.twins X).card) (surplus D X)] at w
  rw [show (longBill D X - debit Q D X) - (funds D X - benchmark Q D X) =
      balance Q D X - surplus D X by rw [balance,surplus];ring]
  linarith only [mul_le_mul_of_nonneg_left w (pow_nonneg (log_natCast_nonneg X) j),l,g]

#print axioms identity
#print axioms precision
#print axioms removed
end
end GapTwo.Screen
