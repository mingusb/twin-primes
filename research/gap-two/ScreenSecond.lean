import ScreenProbe

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {Q X D R z t : ℕ} {P : Finset ℕ} {u : ℕ → ℝ} {B : ℝ}

/-- A test may depend on the entire prime list, the interval and the cutoff.
The coefficients vanish on nonsquarefree d. -/
def bounded (u : ℕ → ℝ) := ∀ d, |u d| ≤ |mu d|
def hits (Q D X : ℕ) (u : ℕ → ℝ) :=
  ∑ p ∈ admitted Q X, mask (outer Q D) u (p+2)

theorem bounded.small (b : bounded u) (d : ℕ) : |u d| ≤ 1 := (b d).trans (mu_bound d)

theorem norm_center (b : bounded u) (Q D : ℕ) :
    |center (outer Q D) u| ≤ volume Q D := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (d.totient:ℝ)⁻¹)]
  have r := congrArg abs (inverse d)
  rw [abs_mul,abs_mul,abs_of_nonneg (pos d),abs_of_nonneg
    (by positivity : (0:ℝ) ≤ (d.totient:ℝ)⁻¹)] at r
  exact (mul_le_mul_of_nonneg_right (b d) (by positivity : (0:ℝ) ≤ (d.totient:ℝ)⁻¹)).trans
    (r.le.trans (mul_le_of_le_one_left (pos d) (mu_bound d)))

theorem first_trunc (g : Tail.Good P) (u : ℕ → ℝ) (D t X : ℕ) :
    |hits (modulus P) D X u - copies (modulus P) D X u (short P t) parity| ≤
      copies (modulus P) D X (fun d => |u d|) (fringe P t) unitWeight := by
  rw [hits,admitted,sum_filter,copies,copies,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p m => ?_)
  have e := cutoff_error g (by omega : 0 < p+2) t
  rw [sieve (Tail.positive g) (by omega : 0 < p+2)] at e
  have v : |mask (outer (modulus P) D) u (p+2)| ≤
      mask (outer (modulus P) D) (fun d => |u d|) (p+2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    split <;> simp
  have r := mul_le_mul v e (abs_nonneg _) ((abs_nonneg _).trans v)
  rw [←abs_mul,mul_sub,mul_ite,mul_one,mul_zero] at r
  exact r

theorem norm_ok (b : bounded u) : bounded (fun d => |u d|) := by
  intro d
  rw [abs_abs]
  exact b d

#print axioms norm_center
#print axioms first_trunc
#print axioms norm_ok
end
end GapTwo.Screen
