module
public import GramAlgebra

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000


noncomputable section

theorem certificate {Q : IntM} {R : Rows} (h : ∀ k, k < 12 → batch Q R (8*k) 8 = true)
    {i j : ℕ} (a : i ∈ range 96) (b : j ∈ range 96) :
    (residualEntry Q R i j).natAbs ≤ 5*10^16 := by
  rw [mem_range] at a b
  have p := h (i/8) (by omega)
  have l := List.all_eq_true.mp p i (by rw [List.mem_range']; exact ⟨i % 8, by omega, by simp; omega⟩)
  exact of_decide_eq_true (List.all_eq_true.mp l j (List.mem_range.mpr b))

def sqs (x : Vec) := ∑ i ∈ range 96, (x i)^2

theorem positive {Q : IntM} {R : Rows} (h : ∀ k, k < 12 → batch Q R (8*k) 8 = true)
    (x : Vec) : 2520*sqs x ≤ sumQ Q x := by
  have row (i : ℕ) (p : i ∈ range 96) :
      (∑ j ∈ range 96,(gram R i j:ℝ)*x i*x j) + 3000*10^16*(x i)^2
        - (5*10^16)*(96*(x i)^2 + sqs x)/2 ≤
      10^16*(∑ j ∈ range 96,(Q i j:ℝ)*x i*x j) := by
    have u := sum_le_sum (s:=range 96)
      (fun j hj => bound Q R x i j (certificate h p hj))
    rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq_of_mem _ _ _ p,← sum_div,
      ← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at u
    simpa only [Nat.cast_ofNat,sqs] using u
  have p := sum_le_sum row
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_div,← mul_sum,
    sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,← mul_sum] at p
  have base := gram_nonneg R x
  unfold sumQ sqs at *
  push_cast at p
  linarith only [p,base]
