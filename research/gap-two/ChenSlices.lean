import ChenDensity

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open Wu2004MeanValue
noncomputable section

theorem each_slice {η : ℝ} {s : Packet.Family} (hp : 0 < η) (hb : Switch.prepared s) :
    ∀ᶠ X : ℕ in atTop, ∀ m ∈ s X,
      ((slice X m).card:ℝ) ≤ (1+5*η)*((X:ℝ)/log X)*weight X m := by
  obtain ⟨C,h⟩ := eventually_atTop.mp (relative_error hp)
  filter_upwards [hb,Switch.available hb C,Switch.available hb 2,eventually_ge_atTop 2] with X w n e hx
  intro m hm
  have p := (w m hm).1
  have pm : (0:ℝ) < m := by exact_mod_cast p
  have px : (2:ℝ) ≤ X := by exact_mod_cast hx
  obtain ⟨_,lu,_⟩ := endpoints hx p (e m hm)
  have lb : (X:ℝ)/m ≤ bot X m :=
    div_le_div_of_nonneg_right (by linarith) pm.le
  have ge := (n m hm).trans lb
  have d : top X m - bot X m = (X:ℝ)/m := by unfold top bot;ring
  have s : bot X m + top X m ≤ 5*((X:ℝ)/m) := by
    unfold top bot
    rw [←add_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) pm.le
  have w := difference hp (e m hm) lb lu d s (h _ ge) (h _ (ge.trans lu))
  rw [slice_card lu,mul_assoc,←weight_identity (by omega) p]
  exact w


theorem mark_cost (k : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ Q ∈ Pool.pool k X, ∀ b ∈ tails X,
    0 ≤ weight X (Triple.join b) ∧
    weight X (Q*Triple.join b) ≤ 1.00007 * weight X (Triple.join b) / Q := by
  filter_upwards [Pool.short k,scale_compare (by norm_num : (0:ℝ)<0.000001),
    eventually_gt_atTop 1] with X a f x
  intro Q j b m
  obtain ⟨q,r⟩ := b
  obtain ⟨i,u⟩ := mem_sigma.mp m
  obtain ⟨p,_,v⟩ := in_range i u
  have l : 1 < (X:ℝ) := by exact_mod_cast x
  have t := Real.log_pos l
  have g := (Pool.good j).1
  have h : 0 < (Q:ℝ) := Nat.cast_pos.mpr g
  have d := Real.log_le_log h (a Q j).1
  rw [Real.log_rpow (by linarith : 0 < (X:ℝ))] at d
  have s := (div_le_iff₀ t).mpr d
  have e := f _ p (by linarith only [v])
  have y : 0 < 1-log ↑(q*r)/log X := by linarith only [e,v]
  have w : 0 < 1-(log (Q:ℝ)/log X+log ↑(q*r)/log X) := by linarith only [s,e,v]
  have z : 1/(1-(log (Q:ℝ)/log X+log ↑(q*r)/log X)) ≤
      1.00007 * (1/(1-log ↑(q*r)/log X)) := by
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ w y]
    linarith only [v,e,s]
  change 0 ≤ weight X (q*r) ∧ weight X (Q*(q*r)) ≤ _
  constructor
  · exact div_nonneg (div_nonneg zero_le_one y.le) (Nat.cast_nonneg _)
  unfold weight Strip.kernel Triple.join
  rw [Nat.cast_mul,Real.log_mul h.ne' (Nat.cast_ne_zero.mpr p.ne'),add_div]
  refine (div_le_div_of_nonneg_right z (by positivity : (0:ℝ) ≤ Q * ((q*r:ℕ):ℝ))).trans_eq ?_
  ring

theorem row_bound (k : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ Q ∈ Pool.pool k X, ∀ b ∈ tails X,
    0 ≤ weight X (Triple.join b) ∧
    ((slice X (Q * Triple.join b)).card:ℝ) ≤
      1.00008 * ((X:ℝ)/log X) * weight X (Triple.join b) / Q := by
  filter_upwards [mark_cost k,each_slice (by norm_num : (0:ℝ)<0.000001) (preparation k),
    eventually_gt_atTop 1] with X d e x
  intro Q j b m
  have h : key (Q,b) ∈ blocks k X := mem_image_of_mem _ (mem_product.mpr ⟨j,m⟩)
  obtain ⟨w,v⟩ := d Q j b m
  have t := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  refine ⟨w,(e _ h).trans ((mul_le_mul_of_nonneg_left v (by positivity)).trans ?_)⟩
  have n : 0 ≤ ((X:ℝ)/log X) * weight X (Triple.join b) / Q := by positivity
  simp only [div_eq_mul_inv] at n ⊢
  linarith only [n]

#print axioms each_slice
#print axioms mark_cost
#print axioms row_bound
end
end GapTwo.Chen
