module
public import DivisorPool

@[expose] public section


namespace GapTwo.Pool
open Strip Strip.Triple Finset Filter Real Classical
noncomputable section

theorem separate (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    Set.PairwiseDisjoint (↑(pool k X) : Set ℕ) (fun Q => Cof.rows Q X) := by
  filter_upwards [short k,Quad.big_min,eventually_gt_atTop 1] with X t b x
  have u {Q R p : ℕ} (i : Q ∈ pool k X)
      (h : p ∈ Cof.rows Q X) (g : p ∈ Cof.rows R X) : Q ∣ R := by
    obtain ⟨_,d,w⟩ := mem_filter.mp g
    have c : Q.Coprime ((p+2)/R) := by
      apply Nat.coprime_of_dvd
      intro q a v e
      have l := Nat.le_of_dvd (good i).1 v
      have o : (Q:ℝ) ≤ (Y X:ℝ)^(0.218:ℝ) :=
        ((t Q i).1.trans (Real.rpow_le_rpow (by positivity)
          (Nat.cast_le.mpr (show X ≤ Y X by unfold Y; omega)) (by norm_num))).trans
          (Real.rpow_le_rpow_of_exponent_le (yp X).le (by norm_num))
      exact (b _ w).not_ge ((Nat.cast_le.mpr ((Nat.minFac_le_of_dvd a.two_le e).trans l)).trans o)
    apply c.dvd_of_dvd_mul_right
    rw [Nat.mul_div_cancel' d]
    exact (mem_filter.mp h).2.1
  intro Q i R j d
  exact disjoint_left.mpr (fun _ a e => d (Nat.dvd_antisymm (u i a e) (u j e a)))

theorem lower (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (mass k X - 1) * forecast X ≤ ((combined k X).card:ℝ) := by
  filter_upwards [separate k,Moving.pay k,Cof.main,short k] with X s r b a
  have y : (∑ Q ∈ pool k X, |Cof.noise Q X|) ≤ forecast X := by
    have f : (∑ Q ∈ pool k X, |Cof.noise Q X|) ≤
        ∑ v ∈ tuples k X, |Cof.noise (Moving.joint v) X| :=
      sum_image_le_of_nonneg (fun _ _ => abs_nonneg _)
    exact (f.trans (sum_le_sum_of_subset_of_nonneg tuples_sub (fun _ _ _ => abs_nonneg _))).trans r
  rw [combined,card_biUnion s,Nat.cast_sum,sub_mul,one_mul,sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl y)
  rw [mass,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro Q m
  have h := (good m).1
  have u : 0 < (Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h)
  have c := positive_c₂
  have f : 0 ≤ forecast X := by unfold forecast;positivity
  have l := (div_le_div_of_nonneg_left f u (Nat.cast_le.mpr (Nat.totient_le _))).trans_lt
    (div_lt_div_of_pos_right (b Q) u)
  rw [one_div,inv_mul_eq_div]
  linarith only [l,Cof.normalized h (a Q m).2,neg_le_abs (Cof.noise Q X)]

#print axioms lower
end
end GapTwo.Pool
