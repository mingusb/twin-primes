import JointMatch
import Strip.LevelSpec

/-! Optimisation of weighted comparisons against the *same* residual.
A combined bound on the signed observation itself is still needed. -/
namespace Calculator.ChenBridge.Sweep
open Filter ShiftTest PrimeWindows.Benchmark
open Strip.Frontier
noncomputable section

def band (B α c : ℝ) (X : ℕ) : Prop :=
  c * forecast X + signed X B α ≤ ((Nested.rows strict X).card:ℝ) ∧
  (Nested.count strict X 3:ℝ) ≤ 0.304805786602 * forecast X ∧
  (nearCount X:ℝ) ≤ 0.08000266684 * forecast X

theorem statement : Claim ↔ ∃ B : ℝ, 0 ≤ B ∧ ∀ α c : ℝ,
    6/11 < α → α ≤ 5/8 → c < 2/α * Real.log (α/(3/11)-1) →
    ∀ᶠ X : ℕ in atTop, band B α c X := by
  unfold Claim band
  simp only [card_target,Survivors.exact_rows]
  rfl

/-- The second prime (if present) gets u points. A far product gets
one. The triple and close-product scores are free real numbers. -/
def observation (X : ℕ) (B α u w z : ℝ) :=
  u*T X + Nested.far strict X + w*Nested.count strict X 3 + z*nearCount X - signed X B α

def threshold (c w z : ℝ) :=
  c - max (1-w) 0 * 0.304805786602 - max (1-z) 0 * 0.08000266684

def gain (X : ℕ) (B α c u w z : ℝ) :=
  threshold c w z * forecast X - observation X B α u w z

theorem payment {d k : ℝ} (u : 0 ≤ d) (b : d ≤ k) (w : ℝ) :
    d ≤ max (1-w) 0 * k + w*d := by
  have m := mul_le_mul_of_nonneg_left b (le_max_right (1-w) 0)
  have n := mul_le_mul_of_nonneg_right (le_max_left (1-w) 0) u
  linarith only [m,n]

variable {B α c : ℝ} {X : ℕ}

/-- Pointwise optimum when the same observed counts are used.
Estimates of the observations could have very different strengths. -/
theorem best_weights (b : band B α c X) (u w z : ℝ) :
    gain X B α c u w z ≤ gain X B α c u 1 1 := by
  have d := payment (Nat.cast_nonneg _) b.2.1 w
  have n := payment (Nat.cast_nonneg _) b.2.2 z
  unfold gain threshold observation
  rw [sub_self,max_self]
  linarith only [d,n]

theorem every_weight (x : 5 ≤ X) (b : band B α c X) (u w z : ℝ) :
    gain X B α c u w z ≤ (1-u)*(T X:ℝ) := by
  have h := b.1
  rw [←Nested.decompose,←Nested.split_pool x] at h
  push_cast at h
  apply (best_weights b u w z).trans
  unfold gain threshold observation
  rw [sub_self,max_self]
  linarith only [h]

theorem strict_test (x : 5 ≤ X) (b : band B α c X) (u w z : ℝ) (l : u < 1)
    (h : observation X B α u w z < threshold c w z * forecast X) : 0 < T X := by
  have r := (sub_pos.mpr h).trans_le (every_weight x b u w z)
  exact Nat.cast_pos.mp (pos_of_mul_pos_right r (sub_nonneg.mpr l.le))

/-- No twin count occurs in the observation when u=0. Allow the two
remaining weights to vary with the interval. -/
theorem exact_search (b : band B α c X) :
    (∃ w z, 0 < gain X B α c 0 w z) ↔
    (Nested.far strict X:ℝ) + Nested.count strict X 3 + nearCount X -
      signed X B α < c*forecast X := by
  have e : 0 < gain X B α c 0 1 1 ↔
      (Nested.far strict X:ℝ) + Nested.count strict X 3 + nearCount X -
      signed X B α < c*forecast X := by
    simp [gain,threshold,observation]
  exact ⟨fun ⟨w,z,h⟩ => e.mp (h.trans_le (best_weights b 0 w z)),
    fun h => ⟨1,1,e.mpr h⟩⟩

#print axioms statement
#print axioms every_weight
#print axioms exact_search
end
end Calculator.ChenBridge.Sweep
