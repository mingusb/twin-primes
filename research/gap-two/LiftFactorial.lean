import LiftTail

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
open scoped Topology
noncomputable section

theorem few_terms (h n : ℕ) (p : 0 < h) : ∀ᶠ X : ℕ in atTop,
    (∑ i ∈ range n, term (1/Drift.scale X) X (h+i)) ≤
    4.04 * (invfact h + cover (h+1)) * forecast X := by
  have f : ∀ᶠ X : ℕ in atTop, ∀ i ∈ range n,
      ((Tail.few X (h+i+1)).card:ℝ) ≤
        4.04 / (h+i).factorial * forecast X * Drift.scale X^(h+i) :=
    (eventually_all_finset _).mpr (fun i _ => Ford.relative (h+i))
  filter_upwards [f,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X a l x
  have b (i : ℕ) (v : i ∈ range n) : term (1/Drift.scale X) X (h+i) ≤
      4.04 * forecast X * invfact (h+i) := by
    have t : Thin.exactCount X (h+i+1) ⊆ Tail.few X (h+i+1) :=
      fun _ w => mem_filter.mpr ⟨(mem_filter.mp w).1,(mem_filter.mp w).2.le⟩
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card t)).trans
      (a i v)) (pow_nonneg (by positivity : 0 ≤ 1 / Drift.scale X) (h+i))).trans_eq ?_
    rw [invfact,div_pow,one_pow];field_simp
  refine (sum_le_sum b).trans ?_
  rw [←Finset.mul_sum,mul_right_comm (4.04:ℝ) (invfact h + cover (h+1))]
  exact mul_le_mul_of_nonneg_left (series_budget p n) (mul_nonneg (by norm_num) (Moving.positive x).le)

theorem tail_relative {h : ℕ} (p : 0 < h) : ∀ᶠ X : ℕ in atTop,
    tail h (1 / Drift.scale X) X ≤ 4.04 * cover h * forecast X := by
  let B := 4.04 * exp 2 + 1
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const B
  rw [zero_mul] at t
  have s := sub_pos.mpr (mul_lt_mul_of_pos_left (telescope p) (by norm_num : (0:ℝ) < 4.04))
  obtain ⟨n,y⟩ := (t.eventually (gt_mem_nhds s)).exists
  filter_upwards [few_terms h n p,mass_relative (by norm_num : (0:ℝ) ≤ 2) zero_lt_one,
      Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1] with X a b l x
  have u := tail_cut (one_div_nonneg.mpr l.le) h X n
  rw [←mul_div_assoc,mul_one] at u
  have v := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (1/2:ℝ)^n)
  rw [←mul_assoc ((1/2:ℝ)^n)] at v
  have w := v.trans (mul_le_mul_of_nonneg_right y.le (Moving.positive x).le)
  linarith only [a,u,w]

def priceAt (h m : ℕ) := 4.04 * cover h / (capacity m:ℝ)

theorem all_deeper {h : ℕ} (p : 0 < h) : ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, h ≤ 2*d+2 →
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤
    priceAt h (2*d+1) * forecast X := by
  filter_upwards [tail_relative p,Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X a l
  intro d u
  have g : 0 < gain (2*d+1) := zero_lt_one.trans_le (gain_ge _)
  have z : 0 < (capacity (2*d+1):ℝ) := by unfold capacity; positivity
  have b := (tail_loss (m:=2*d+1) (X:=X) u (one_div_nonneg.mpr l.le)).trans
    (mul_le_mul_of_nonneg_left a g.le)
  rw [show 1/2 * (1/Drift.scale X) = ratioRate X by unfold ratioRate;ring] at b
  rw [difference,priceAt]
  field_simp
  linarith only [b]

theorem together (B : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → h ≤ B →
    ∀ d : ℕ, h ≤ 2*d+2 →
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤ priceAt h (2*d+1) * forecast X := by
  have y := (eventually_all_finset (Icc 1 B)).mpr (fun h l => all_deeper (h:=h) (mem_Icc.mp l).1)
  filter_upwards [y] with X x
  exact fun h p q => x h (mem_Icc.mpr ⟨p,q⟩)

#print axioms tail_relative
#print axioms all_deeper
#print axioms together
end
end GapTwo.Lift
