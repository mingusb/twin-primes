import Boundary

/-! All misses now pay, including two prime factors. The affine
alternative needs only the same two moments as the earlier score. -/
namespace GapTwo.Every
open Strip Filter Real Finset Classical
open ArithmeticFunction hiding log
noncomputable section

def geometric (r : ℝ) (k : ℕ) := if k = 1 then 1 else -r^(k-1)
def affine (r : ℝ) (k : ℕ) := (3-2*(k:ℝ))*r^(k-1)
def score (r : ℝ) := Tail.total (geometric r)
def linear (r : ℝ) := Tail.total (affine r)

theorem geometric_eq (r : ℝ) (X : ℕ) :
    score r X = 2*((Soft.twins X).card:ℝ) - Soft.mass r X := by
  rw [score,Tail.total,Soft.twins,←sum_boole,Finset.mul_sum,Soft.mass,Tail.total,
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp only [←cardFactors_eq_one_iff_prime,geometric]
  generalize cardFactors (p+2) = k
  by_cases b : k = 1
  · subst k
    norm_num
  simp [b]

theorem affine_eq (r : ℝ) (X : ℕ) :
    linear r X = 3*Soft.mass r X - 2*Soft.first r X := by
  simp only [linear,Tail.total,affine,Soft.mass,Soft.first,Finset.mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

theorem fine {r : ℝ} (a : 0 ≤ r) (X : ℕ) :
    linear r X ≤ score r X ∧ score r X ≤ ((Soft.twins X).card:ℝ) := by
  rw [score,Tail.total,linear,Tail.total,Soft.twins,←sum_boole]
  constructor
  · apply sum_le_sum
    intro p _
    have v := cardFactors_pos_iff_one_lt.mpr (show 1 < p+2 by omega)
    generalize cardFactors (p+2) = k at v ⊢
    by_cases h : k = 1
    · subst k
      norm_num [geometric,affine]
    have t : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    rw [geometric,if_neg h,affine,←neg_one_mul (r^(k-1))]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg a _)
  apply sum_le_sum
  intro p _
  simp only [geometric,←cardFactors_eq_one_iff_prime]
  split
  · exact le_rfl
  exact neg_nonpos.mpr (pow_nonneg a _)

theorem failure {s : ℝ} (a : 0 ≤ s) (b : s < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, Graded.ratio s X ≤ r →
      linear r X ≤ score r X ∧ score r X < 0 := by
  obtain ⟨k,p,h⟩ := Graded.choose_band b
  filter_upwards [Moving.dominates_power (show 0 < k by omega) h zero_lt_one,
    Drift.scale_limit.eventually (eventually_gt_atTop 1)] with X t x
  have y := Real.one_le_rpow x.le a
  have v : 0 < Drift.scale X := by linarith
  have q : 0 < Graded.ratio s X := by unfold Graded.ratio;positivity
  have u : Graded.ratio s X ≤ 1 := inv_le_one_of_one_le₀ y
  intro r j
  have f := q.le.trans j
  refine ⟨(fine f X).1,?_⟩
  have d (i : ℕ) (l : 2 ≤ i) : geometric r i ≤ 0 := by
    rw [geometric,if_neg (show i ≠ 1 by omega)]
    exact neg_nonpos.mpr (pow_nonneg f _)
  have e (i : ℕ) (l : k-1+2 ≤ i) (w : i ≤ k-1+5) :
      geometric r i ≤ -(Graded.ratio s X)^(k+3) := by
    rw [geometric,if_neg (show i ≠ 1 by omega),neg_le_neg_iff]
    exact (pow_le_pow_of_le_one q.le u (show i-1 ≤ k+3 by omega)).trans
      (pow_le_pow_left₀ q.le j _)
  refine (Miss.balance (k-1) (by simp [geometric]) d e X).trans_lt (sub_neg.mpr ?_)
  rw [Graded.ratio,inv_pow,lt_inv_mul_iff₀ (by positivity),←Real.rpow_mul_natCast v.le]
  simpa only [one_mul,Nat.cast_add,Nat.cast_ofNat] using t

#print axioms geometric_eq
#print axioms affine_eq
#print axioms fine
#print axioms failure
end
end GapTwo.Every
