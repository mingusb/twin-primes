module
public import CountBoundary

@[expose] public section


/-! Divide survivor products into two classes by the ratio of their prime
factors. The pivot is the exact integer comparison (r/q)^100 ≤ q*r. -/
namespace ShiftTest
open Classical ArithmeticFunction Finset
noncomputable section

def semiRows (X : ℕ) :=
  (primes X).filter fun p => clean X (p+2) ∧ cardFactors (p+2) = 2

def closeFactors (n : ℕ) : Prop := n ^ 99 ≤ n.minFac ^ 200

def nearCount (X : ℕ) := ((semiRows X).filter fun p => closeFactors (p+2)).card
def farCount (X : ℕ) := ((semiRows X).filter fun p => ¬ closeFactors (p+2)).card

theorem extract_pair {n : ℕ} (hn : 2 ≤ n) (h : cardFactors n = 2) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ q = n.minFac ∧ q*r = n := by
  let q := n.minFac
  let r := n/q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have mul : q*r = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hr : r ≠ 0 := by intro e; rw [e,mul_zero] at mul; omega
  have prime : r.Prime := by
    rw [← mul,cardFactors_mul hq.ne_zero hr,cardFactors_apply_prime hq] at h
    exact cardFactors_eq_one_iff_prime.mp (by omega)
  exact ⟨q,r,hq,prime,Nat.minFac_le_of_dvd prime.two_le ⟨q,(mul_comm r q).trans mul |>.symm⟩,
    rfl,mul⟩

theorem ratio {n q r : ℕ} (hq : 0 < q) (hr : 0 < r) (h : q = n.minFac) (e : q*r = n) :
    closeFactors n ↔ r ^ 100 ≤ q ^ 100 * n := by
  unfold closeFactors
  rw [← h,← e,mul_pow]
  have k : 0 < q^99 := by positivity
  conv_lhs => rw [← mul_le_mul_iff_left₀ hr]
  conv_rhs => rw [← mul_le_mul_iff_right₀ k]
  ring_nf

theorem by_size (X : ℕ) :
    T X + nearCount X + farCount X + D X = H X := by
  have e : nearCount X + farCount X = B X :=
    card_filter_add_card_filter_not (s:=semiRows X) (fun p => closeFactors (p+2))
  rw [Nat.add_assoc (T X), e, exact_partition]

def balancedCoefficient := 4 * Real.log (101/99)

theorem coefficient : balancedCoefficient < 0.08001 := by
  have e := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.0200025 by norm_num)
  have h : Real.log (101/99) < 0.0200025 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  unfold balancedCoefficient
  linarith

#print axioms extract_pair
#print axioms ratio
#print axioms by_size
#print axioms coefficient
end
end ShiftTest
