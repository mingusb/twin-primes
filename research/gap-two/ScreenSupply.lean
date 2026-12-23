import ScreenUniform

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (V W)
variable {P : Finset ℕ} {D X t z : ℕ} {B θ ε : ℝ}

theorem one_term (Q p : ℕ) :
    outer Q 1 = {1} ∧ entry 1 p = 1 := by
  constructor
  · ext d
    rw [outer,mem_filter,odds_iff,mem_singleton]
    exact ⟨fun m => le_antisymm m.1.2.1 m.1.1,by rintro rfl; simp⟩
  simp [entry,shareOf]

theorem first_income (P : Finset ℕ) (X : ℕ) : income P 1 X = (primes X).card * V P := by
  simp [income,expected,(one_term (modulus P) 0).1,shareOf]

theorem first_size (s : P ⊆ Barrier.head X) :
    actual (modulus P) 1 X (modulus P).divisors mu = (admitted (modulus P) X).card := by
  have y := Tail.positive ((Thin.good (by positivity : 0 ≤ (X:ℝ))).sub s)
  rw [actual]
  simp only [localSum,(one_term (modulus P) 0).1,sum_singleton,one_dvd,if_true,
    fun p => (one_term (modulus P) p).2,one_mul,fun p : ℕ => sieve y (by omega : 0 < p+2)]
  rw [sum_boole,admitted]

theorem census_error (x : 2 ≤ X) (s : P ⊆ Barrier.head X) :
    |((admitted (modulus P) X).card:ℝ) - (primes X).card * V P| ≤
      |net P 1 X - (Soft.twins X).card| + reserve X := by
  have z := account x s 1
  rw [first_size s] at z
  have v : ((admitted (modulus P) X).card:ℝ) - (primes X).card * V P =
      -(net P 1 X - (Soft.twins X).card) + extra (modulus P) X := by
    rw [net,first_income]
    linarith only [z]
  rw [v]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg (extras (modulus P) X).1]
  exact add_le_add le_rfl (extras (modulus P) X).2

theorem estimate (y : 0 ≤ θ) (u : θ < 1/2) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (P : Finset ℕ) (t z : ℕ), P ⊆ Barrier.head X →
      (∀ q ∈ P, q ≤ z) → 1 ≤ z → (z:ℝ)^(t+1) ≤ (X:ℝ)^θ →
      limitCost 3 (ε/2/5) * (log X)^(3+j+1) ≤ (3:ℝ)^(t+1) →
      (log X)^j * |((admitted (modulus P) X).card:ℝ) - (primes X).card * V P| ≤
        ε * forecast X := by
  filter_upwards [general (by decide : 1 ≤ 3) y u j (half_pos e),
    overpayment j (half_pos e),eventually_ge_atTop 2] with X h g x P t z s l a d w
  have z₁ := h P 1 t z s l a (by simpa using d) (by simpa using w)
  linarith only [mul_le_mul_of_nonneg_left (census_error x s) (pow_nonneg (log_natCast_nonneg X) j),
    z₁,g]

#print axioms first_income
#print axioms first_size
#print axioms census_error
#print axioms estimate
end
end GapTwo.Screen
