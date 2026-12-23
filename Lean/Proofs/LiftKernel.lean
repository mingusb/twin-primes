module
public import GlobalDeficit

@[expose] public section


/-! Repeated cancellation in the two-moment test.
The input to the recursion consists only of the positive sums F_X(t). -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
open GapTwo.Moments
noncomputable section

/-- For odd depth we reverse this sign to get a lower bound. -/
def raw : ℕ → ℝ → ℕ → ℝ
  | 0, r, X => Soft.mass r X
  | m+1, r, X => raw m r X - 2^(m+1) * raw m (r/2) X

/-- The multiplier on a single twin, up to the alternating sign. -/
def gain : ℕ → ℝ
  | 0 => 1
  | m+1 => (2^(m+1) - 1) * gain m

/-- The multiplier on a partner with j+1 prime factors. -/
def residual : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, j => (1 - 2^(m+1) / 2^j) * residual m j

def value (d : ℕ) (r : ℝ) (X : ℕ) := -raw (2*d+1) r X

theorem original (r : ℝ) (X : ℕ) : value 0 r X = gap r X := by
  simp [value,raw,gap,neg_sub]

theorem expansion (m : ℕ) (r : ℝ) (X : ℕ) :
    raw m r X = ∑ p ∈ primes X,
      residual m (cardFactors (p+2)-1) * r^(cardFactors (p+2)-1) := by
  induction m generalizing r with
  | zero => simp [raw,residual,Soft.mass,Tail.total]
  | succ m ih =>
    rw [raw,ih,ih,Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [residual,div_pow]
    ring

theorem zero_after {m j : ℕ} (a : 0 < j) (b : j ≤ m) :
    residual m j = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [residual]
    rcases (Nat.le_succ_iff.mp b) with h|h
    · rw [ih h,mul_zero]
    rw [h,div_self (by positivity),sub_self,zero_mul]

theorem decreasing (m : ℕ) {j : ℕ} (p : 0 < j) :
    0 ≤ residual (m+1) j ∧ residual (m+1) j ≤ residual m j := by
  induction m with
  | zero =>
    simp only [residual,mul_one]
    have v : (2:ℝ)^(0+1) ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) p
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr v),sub_le_self _ (by positivity)⟩
  | succ m ih =>
    by_cases h : j ≤ m+1
    · rw [zero_after p h,zero_after p (by omega)]
      exact ⟨le_rfl,le_rfl⟩
    rw [residual]
    have v : (2:ℝ)^(m+1+1) ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr v)) ih.1,
      mul_le_of_le_one_left ih.1 (sub_le_self _ (by positivity))⟩

theorem unit (m : ℕ) {j : ℕ} (p : 0 < j) :
    0 ≤ residual m j ∧ residual m j ≤ 1 := by
  induction m with
  | zero => simp [residual]
  | succ m ih => exact ⟨(decreasing m p).1,(decreasing m p).2.trans ih.2⟩

theorem at_zero (m : ℕ) : residual m 0 = (-1:ℝ)^m * gain m := by
  induction m with
  | zero => norm_num [gain,residual]
  | succ m ih => rw [residual,ih,gain,pow_succ (-1:ℝ),pow_zero,div_one]; ring

theorem at_pair (d : ℕ) : residual (2*d+1) 0 = -gain (2*d+1) := by
  rw [at_zero,pow_succ,pow_mul]
  norm_num

#print axioms expansion
#print axioms zero_after
#print axioms unit
#print axioms at_pair
end
end GapTwo.Lift
