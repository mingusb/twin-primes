module
public import QuadReady

@[expose] public section


namespace GapTwo.Quad
open Strip Strip.Triple Real Finset Filter Classical
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def row (X : ℕ) (b : ℝ) := ∑ q ∈ band X 0.218 b, (1:ℝ)/q

theorem row_bound {b t : ℝ} (h : 0.218 < b) (e : log (b/0.218) < t) :
    ∀ᶠ X : ℕ in atTop, row X b < t := by
  have v := (tendsto_weightedPrimeReciprocalLogSum_const (a:=0.218) (b:=b) (c:=1)
    (by norm_num) h).comp y_top
  rw [one_mul] at v
  exact v.eventually (gt_mem_nhds e)

theorem row_pos (X : ℕ) (b : ℝ) : 0 ≤ row X b :=
  sum_nonneg (fun _ _ => by positivity)

theorem volume (X : ℕ) :
    (∑ m ∈ group X, (1:ℝ)/m) ≤ row X 0.25 * (row X 0.261 * row X 0.282) := by
  have z : (∑ m ∈ group X, (1:ℝ)/m) ≤ ∑ m ∈ (box X).image joint, (1:ℝ)/m :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have v : (∑ m ∈ (box X).image joint, (1:ℝ)/m) ≤
      ∑ t ∈ box X, (1:ℝ)/joint t := by
    apply sum_image_le_of_nonneg
    intro m _
    positivity
  refine (z.trans v).trans_eq ?_
  rw [box,sum_product,row,row,row,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_product,sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro q _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  simp [joint,mul_comm,mul_left_comm]



end
end GapTwo.Quad
