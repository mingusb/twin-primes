module
public import GramSpec

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000


noncomputable section
abbrev Vec := ℕ → ℝ
def sumQ (Q : IntM) (x : Vec) := ∑ i ∈ range 96, ∑ j ∈ range 96, (Q i j:ℝ) * x i * x j
def gram (R : Rows) (i j : ℕ) := dot 96 (R i) (R j)

theorem gram_nonneg (R : Rows) (x : Vec) : 0 ≤ sumQ (gram R) x := by
  have e : sumQ (gram R) x =
      ∑ k ∈ range 96, (∑ i ∈ range 96, (item (R i) k : ℝ) * x i)^2 := by
    unfold sumQ gram
    simp only [dot_sum, sum_mul]
    have f (i : ℕ) :
        (∑ j ∈ range 96, ∑ k ∈ range 96, (item (R i) k:ℝ)*item (R j) k*x i*x j) =
        ∑ k ∈ range 96, (item (R i) k:ℝ)*x i * ∑ j ∈ range 96, (item (R j) k:ℝ)*x j := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp_rw [f]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [←sum_mul, sq]
  rw [e]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem lower_error {e : ℝ} (p : |e| ≤ 5*10^16) (x y : ℝ) :
    -(5*10^16)*(x^2+y^2)/2 ≤ e*x*y := by
  obtain ⟨a,b⟩ := abs_le.mp p
  rcases le_total (x*y) 0 with l|l
  · linarith only [mul_le_mul_of_nonpos_right b l,sq_nonneg (x+y)]
  · linarith only [mul_le_mul_of_nonneg_right a l,sq_nonneg (x-y)]

theorem bound (Q : IntM) (R : Rows) (x : Vec) (i j : ℕ)
    (p : (residualEntry Q R i j).natAbs ≤ 5*10^16) :
    (gram R i j:ℝ)*x i*x j
        + (if i = j then 3000*10^16*x i^2 else 0)
        - (5*10^16)*(x i^2+x j^2)/2 ≤ (10:ℝ)^16*((Q i j:ℝ)*x i*x j) := by
  have g : |(residualEntry Q R i j:ℝ)| ≤ 5*10^16 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast p
  have v := lower_error g (x i) (x j)
  unfold residualEntry at v
  unfold gram
  split_ifs at * <;> try subst j
  all_goals push_cast at v
  all_goals linarith only [v]
