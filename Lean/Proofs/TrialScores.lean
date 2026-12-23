module
public import EraseSource
public import ScoreProof
public import TiltProjection

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)

def changed (n : ℕ) := Schur.weight (d.firstBlock n) (d.y₁ n) (d.y₂ n) (d.v₁ n) (d.v₂ n)

theorem covers (n : ℕ) : 0 ≤ changed d n ∧ d.T n ≤ changed d n := by
  have h := (pointwise_changed (d.first n) (d.y₁ n) (d.y₂ n) (d.v₁ n) (d.v₂ n)).1
  have p : 0 ≤ allowance (d.y₁ n) (d.y₂ n) := by unfold allowance; positivity
  have q := max_le_iff.mp ((le_add_of_nonneg_right p).trans h)
  exact ⟨(mul_nonneg (by norm_num [Schur.guard]) (sq_nonneg _)).trans q.1,q.2⟩

variable (x)
def avg (f : ℕ → ℝ) := ∑ n ∈ Localize.band x c, normalize φ x n * f n
def active (H : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ Localize.band x c, normalize φ x n * f n * (hits H n).card
def score (H : Finset ℕ) (f : ℕ → ℝ) := active x φ c H f / avg x φ c f

variable {x}
theorem transfer {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n ∧ d.T n ≤ f n) :
    Erase.charge φ c d ≤ active x φ c H f ∧
    active x φ c H f ≤ avg x φ c f * H.card := by
  constructor
  · simp only [active,Erase.charge,productSum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro n hn
    rw [mul_comm _ (↑(hits H n).card : ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have p : x < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have a := mul_le_mul_of_nonneg_left (hf n).2 (Localize.nonnegative φ x n)
    rw [d.erase_hit p hi,pow_two] at a
    linarith only [a]
  · unfold active avg
    rw [sum_mul]
    apply sum_le_sum
    intro n _
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le H _))
      (mul_nonneg (Localize.nonnegative φ x n) (hf n).1)

theorem divide {f : ℕ → ℝ} {w p : ℝ} (hf : ∀ n, 0 ≤ f n ∧ d.T n ≤ f n)
    (u : avg x φ c f ≤ w) (v : p ≤ Erase.charge φ c d) (hp : 0 < p) :
    0 < avg x φ c f ∧ p / w ≤ score x φ c H f := by
  obtain ⟨a,b⟩ := transfer d φ c hf
  have l := v.trans a
  have h : 0 < avg x φ c f := pos_of_mul_pos_left ((hp.trans_le l).trans_le b)
    (Nat.cast_nonneg _)
  exact ⟨h,div_le_div₀ (hp.le.trans l) l h u⟩
#print axioms divide

end
end PrimeWindows.Gap.TrialBounds
