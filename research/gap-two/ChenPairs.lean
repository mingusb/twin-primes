import ChenUniform

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

def tails (X : ℕ) := (medium X).sigma (nextBand X)
def key (b : ℕ × Strip.Pair) := b.1 * Triple.join b.2
def blocks (k X : ℕ) := ((Pool.pool k X) ×ˢ tails X).image key
def volume (k X : ℕ) : ℝ := ∑ Q ∈ Pool.pool k X, price Q

theorem second : ∀ᶠ X : ℕ in atTop,
    (∑ b ∈ tails X, Strip.weight X (Triple.join b)) ≤ 0.49101 := by
  have w := (tendsto_weightedPrimeReciprocalLogSum (f:=tangent) (a:=0.1) (b:=H)
    (by norm_num) (by norm_num [H]) Poly.continuous).comp y_top
  filter_upwards [all_rows,w.eventually (gt_mem_nhds outer_price)] with X a b
  refine le_trans ?_ b.le
  change _ ≤ ∑ q ∈ medium X, tangent (atLog X q) / q
  rw [tails,sum_sigma]
  apply sum_le_sum
  intro q m
  obtain ⟨_,u,v⟩ := band_mem.mp m
  exact a q m ⟨u.le,v⟩

theorem in_range {X : ℕ} {q r : ℕ} (hq : q ∈ medium X) (hr : r ∈ nextBand X q) :
    0 < q*r ∧ 1/3 < atLog X (q*r) ∧ atLog X (q*r) ≤ 2/3 := by
  obtain ⟨pq,l,_⟩ := band_mem.mp hq
  obtain ⟨pr,g,_⟩ := band_mem.mp hr
  obtain ⟨f,h⟩ := pair_range hq hr
  unfold H at g
  exact ⟨Nat.mul_pos pq.pos pr.pos,by linarith,h⟩

theorem balanced : ∀ᶠ X : ℕ in atTop, ∀ b ∈ tails X, Packet.fits X (Triple.join b) := by
  filter_upwards [power_gap (C:=(4:ℝ)^(1/4:ℝ)) (by norm_num : (1:ℝ)/4<1/3),
    eventually_gt_atTop 1] with X g x
  rintro ⟨q,r⟩ v
  obtain ⟨i,j⟩ := mem_sigma.mp v
  obtain ⟨p,l,h⟩ := in_range i j
  have y : (X:ℝ) ≤ Y X := by exact_mod_cast (show X ≤ Y X by unfold Y;omega)
  have t : (Y X:ℝ) ≤ scale X := by exact_mod_cast (show Y X ≤ scale X by unfold Y scale;omega)
  refine ⟨p,?_,?_⟩
  · rw [scale_cast,Real.mul_rpow (by norm_num) (by positivity)]
    exact ((g.trans (Real.rpow_le_rpow (by positivity) y (by norm_num))).trans_lt
      ((lt_log p).mp l)).le
  exact (((Triple.log_le p).mp h).trans (Real.rpow_le_rpow (yp0 X).le t (by norm_num))).trans
    (Real.rpow_le_rpow_of_exponent_le ((yp X).le.trans t) (by norm_num))

theorem preparation (k : ℕ) : Switch.prepared (blocks k) := by
  filter_upwards [balanced,Pool.short k,eventually_gt_atTop 1] with X h a x
  intro m g
  obtain ⟨⟨Q,b⟩,v,rfl⟩ := mem_image.mp g
  obtain ⟨j,w⟩ := mem_product.mp v
  obtain ⟨p,l,e⟩ := h b w
  have q := (Pool.good j).1
  have y : 1 ≤ (scale X:ℝ) := by exact_mod_cast (show 1 ≤ scale X by unfold scale;omega)
  unfold key
  refine ⟨Nat.mul_pos q p,?_,?_⟩ <;> rw [Nat.cast_mul]
  · exact ((Real.rpow_le_rpow_of_exponent_le y (by norm_num : (1:ℝ)/5 ≤ 1/4)).trans l).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr q))
  have d : (Q:ℝ) ≤ (scale X:ℝ)^(1/20:ℝ) :=
    ((a Q j).1.trans (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (show X ≤ scale X by unfold scale;omega)) (by norm_num))).trans
      (Real.rpow_le_rpow_of_exponent_le y (by norm_num))
  refine (mul_le_mul d e (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add (by linarith : 0 < (scale X:ℝ))]
  norm_num

#print axioms second
#print axioms preparation
end
end GapTwo.Chen
