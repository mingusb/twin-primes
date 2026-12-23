import ChenCredit

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

def squares (X : ℕ) := (primes X).filter (fun p => ∃ q ∈ medium X, q*q ∣ p+2)

theorem squares_le (X : ℕ) :
    ((squares X).card:ℝ) ≤ ((Y X:ℝ)/edge X 0.1) * (∑ q ∈ medium X, 1/(q:ℝ)) := by
  let A (q : ℕ) := (Icc 1 (Y X)).filter (fun n => q*q ∣ n)
  have f : Set.MapsTo (fun p => p+2) ↑(squares X) ↑((medium X).biUnion A) := by
    intro p m
    obtain ⟨i,q,b,d⟩ := mem_filter.mp m
    have y := (mem_Ioc.mp (mem_filter.mp i).1).2
    change p+2 ∈ (medium X).biUnion A
    exact mem_biUnion.mpr ⟨q,b,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨by omega,by unfold Y;omega⟩,d⟩⟩
  have t := (card_le_card_of_injOn _ f (fun _ _ _ _ e => Nat.add_right_cancel e)).trans
    card_biUnion_le
  refine (Nat.cast_le.mpr t).trans ?_
  rw [Nat.cast_sum,Finset.mul_sum]
  apply sum_le_sum
  intro q m
  obtain ⟨p,b,_⟩ := band_mem.mp m
  have v := Nat.mul_pos p.pos p.pos
  have i := (lt_log p.pos).mp b
  unfold A
  rw [Load.multiples v,card_image_of_injective _
    (fun _ _ e => Nat.eq_of_mul_eq_mul_left v e),Nat.card_Icc,Nat.add_sub_cancel]
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_mul,div_mul_eq_div_div,mul_one_div]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (ep X 0.1) i.le) (Nat.cast_nonneg _)

theorem square_bill : ∀ᶠ X : ℕ in atTop, ((squares X).card:ℝ) ≤ 0.000001 * forecast X := by
  have w := (tendsto_weightedPrimeReciprocalLogSum_const (a:=0.1) (b:=H) (c:=1)
    (by norm_num) (by norm_num [H])).comp y_top
  rw [one_mul] at w
  have y : log (H/0.1) < 2 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num [H])).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 4)
    norm_num [H,sum_range_succ,Nat.factorial]
  have v : Tendsto (fun X : ℕ => (log X / (X:ℝ)^(0.05:ℝ))^2) atTop (𝓝 (0^2:ℝ)) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<0.05)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 2
  have c := positive_c₂
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at v
  filter_upwards [v.eventually (gt_mem_nhds (show 0 < 0.00000025*c₂ by positivity)),
    w.eventually (gt_mem_nhds y),eventually_gt_atTop 1] with X r l x
  have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have t := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  rw [div_pow,←Real.rpow_mul_natCast p.le,show (0.05:ℝ)*((2:ℕ):ℝ)=0.1 by norm_num,
    div_lt_iff₀ (by positivity)] at r
  have j : (Y X:ℝ) / edge X 0.1 ≤ 4*X / (X:ℝ)^(0.1:ℝ) := by
    apply div_le_div₀ (by positivity) (by exact_mod_cast (show Y X ≤ 4*X by unfold Y;omega))
      (by positivity)
    exact Real.rpow_le_rpow p.le (Nat.cast_le.mpr (show X ≤ Y X by unfold Y;omega)) (by norm_num)
  change (∑ q ∈ medium X, 1/(q:ℝ)) < 2 at l
  refine (squares_le X).trans ((mul_le_mul j l.le (by positivity) (by positivity)).trans ?_)
  rw [forecast]
  field_simp
  linarith only [r]

#print axioms squares_le
#print axioms square_bill
end
end GapTwo.Chen
