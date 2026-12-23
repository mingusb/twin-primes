module
public import MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrincipalMoving
public import MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowPayment

@[expose] public section


/-! Pan (2.4)'s actual principal remainder for Liu's weight, before division by φ(q).
This does not assert any estimate for the nonprincipal-character contribution. -/
namespace AnalyticNumberTheory.LargeSieve.PanPrincipal
open Classical Finset Filter
open MathlibNt.SieveTheory.LiuWeight
open scoped BigOperators Topology
noncomputable section

def coprimePrimeCount (t q : ℕ) : ℝ :=
  ∑ p ∈ range (t + 1), if p.Prime ∧ p.Coprime q then (1 : ℝ) else 0

/-- The literal prime deletion is bounded by ω(q); q must be positive. -/
theorem abs_primeCount_sub_coprimePrimeCount_le (t q : ℕ) (hq : 0 < q) :
    |primeCount t - coprimePrimeCount t q| ≤ (q.primeFactors.card : ℝ) := by
  have h := PanLow.norm_primePrefix_sub_coprimePrimePrefix_le
    (1 : DirichletCharacter ℂ 1) t q hq
  have hev (p : ℕ) : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
    have hx : (p : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hx]
    simp
  have hid : ((primeCount t - coprimePrimeCount t q : ℝ) : ℂ) =
      PanLow.primePrefix (1 : DirichletCharacter ℂ 1) t -
        PanLow.coprimePrimePrefix (1 : DirichletCharacter ℂ 1) t q := by
    unfold primeCount coprimePrimeCount PanLow.primePrefix PanLow.coprimePrimePrefix
    push_cast
    simp only [hev, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  rw [← hid, Complex.norm_real, Real.norm_eq_abs] at h
  exact h




end
end AnalyticNumberTheory.LargeSieve.PanPrincipal