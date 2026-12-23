import QuadReady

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

theorem ceiling : ∀ᶠ X : ℕ in atTop,
    Packet.total X group ≤ 4.05 * (row X 0.25 * (row X 0.261 * row X 0.282)) := by
  filter_upwards [Triple.scale_compare (by norm_num : (0:ℝ) < 0.002),ready] with X s k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (volume X) (by norm_num : (0:ℝ) ≤ 4.05))
  rw [Packet.total,Finset.mul_sum]
  apply sum_le_sum
  intro m h
  have u : atLog X m ≤ 3/4 := (mem_filter.mp h).2
  have t := s m (k m h).1 (u.trans (by norm_num))
  rw [weight,mul_one_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [kernel,div_le_iff₀ (by linarith only [u,t])]
  linarith only [u,t]

theorem cap : ∀ᶠ X : ℕ in atTop, Packet.total X group ≤ 0.027 := by
  have u : log (0.25/0.218) < 0.14 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.14) 4)
    norm_num [sum_range_succ,Nat.factorial]
  have v : log (0.261/0.218) < 0.182 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.182) 4)
    norm_num [sum_range_succ,Nat.factorial]
  have w : log (0.282/0.218) < 0.26 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.26) 4)
    norm_num [sum_range_succ,Nat.factorial]
  filter_upwards [ceiling,row_bound (by norm_num) u,row_bound (by norm_num) v,
    row_bound (by norm_num) w] with X s a b c
  have l := mul_le_mul b.le c.le (row_pos X _) (by norm_num)
  have y := mul_le_mul a.le l (mul_nonneg (row_pos X _) (row_pos X _)) (by norm_num)
  linarith only [y,s]

#print axioms cap
end
end GapTwo.Quad
