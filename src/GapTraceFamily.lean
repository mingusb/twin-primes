import GapTraceCost
import GapLongPairs

/-! Any number of marks, the same argument. Assume an identical
off-diagonal inner product for each pair of coordinate integrals.
Only pairs that can be too far apart incur a charge. The result
does not bound the frequency of actual pairs. -/
namespace PrimeWindows.Gap.Trace
open Finset Classical
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure EqualTraces (s : Finset ℕ) (F : E) (v : ℕ → E) (B J R : ℝ) : Prop where
  one : ∑ i ∈ s, ⟪F,v i⟫_ℝ = J
  diag : ∀ i ∈ s, ⟪v i,v i⟫_ℝ = B * ⟪F,v i⟫_ℝ
  two : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫_ℝ = R

namespace EqualTraces
variable {s : Finset ℕ} {F : E} {v : ℕ → E} {B J R : ℝ}
  (t : EqualTraces s F v B J R)
include t

theorem square :
    ⟪∑ i ∈ s, v i, ∑ j ∈ s, v j⟫_ℝ = B*J + ((s.card*(s.card-1):ℕ):ℝ)*R := by
  have row (i : ℕ) (h : i ∈ s) :
      ⟪v i,∑ j ∈ s,v j⟫_ℝ = B*⟪F,v i⟫_ℝ + ((s.card-1:ℕ):ℝ)*R := by
    rw [inner_sum,← add_sum_erase s _ h,t.diag i h]
    have eq : (∑ j ∈ s.erase i, ⟪v i,v j⟫_ℝ) = ∑ _j ∈ s.erase i, R := by
      refine sum_congr rfl (fun j m => ?_)
      exact t.two i h j (mem_erase.mp m).2 (mem_erase.mp m).1.symm
    rw [eq,sum_const,card_erase_of_mem h,nsmul_eq_mul]
  rw [sum_inner,sum_congr rfl row,sum_add_distrib,← mul_sum,t.one,sum_const,
    nsmul_eq_mul,Nat.cast_mul,mul_assoc]

theorem projection (a : ℝ) :
    (2*a-B)*J - a^2*⟪F,F⟫_ℝ ≤ ((s.card*(s.card-1):ℕ):ℝ)*R := by
  have h : ⟪F,∑ i ∈ s, v i⟫_ℝ = J := by rw [inner_sum,t.one]
  have q := real_inner_self_nonneg (x := (∑ i ∈ s, v i) - a • F)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, t.square,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm F (∑ i ∈ s, v i), h] at q
  linarith only [q]

theorem large (adm : Admissible s) (k : 45 ≤ s.card)
    (b : B ≤ 0.2866) (j : 0 ≤ J) (r : 0 ≤ R) {C : ℝ}
    (cost : (pairCount s:ℝ)*(8*R) ≤ C) :
    J ≤ ⟪F,F⟫_ℝ + C := by
  have n : ((s.card*(s.card-1):ℕ):ℝ) ≤ 26*(pairCount s:ℝ) := by
    exact_mod_cast fraction adm k
  have h := mul_le_mul_of_nonneg_right n r
  have p := t.projection 1.8
  linarith only [p,h,cost,mul_le_mul_of_nonneg_right b j,j,
    real_inner_self_nonneg (x:=F)]

theorem thirtyFive (adm : Admissible s) (k : s.card = 35) (b : B ≤ 0.23602687)
    (j : 0 ≤ J) (r : 0 ≤ R) (weak : J ≤ 1.01597*⟪F,F⟫_ℝ) {C : ℝ}
    (cost : (pairCount s:ℝ)*(8*R) ≤ C) :
    J ≤ ⟪F,F⟫_ℝ + C := by
  have num := triangular 2 adm (by omega)
  have h := mul_le_mul_of_nonneg_right
    (show (3:ℝ) ≤ (pairCount s:ℝ) by exact_mod_cast (show 3 ≤ pairCount s by omega)) r
  have p := t.projection 1
  rw [k,show ((35*(35-1):ℕ):ℝ) = 1190 by norm_num] at p
  linarith only [h,cost,p,weak,j,mul_le_mul_of_nonneg_right b j,real_inner_self_nonneg (x:=F)]

end EqualTraces
#print axioms EqualTraces.large
#print axioms EqualTraces.thirtyFive
end
end PrimeWindows.Gap.Trace
