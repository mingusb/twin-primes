module
public import LiftCount

@[expose] public section


/-! Every subtriangle of the input table gives another interval for
the same integer count, including the even estimates. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

theorem signs (m : ℕ) : residual m 0 = (-1:ℝ)^m * gain m := by
  induction m with
  | zero => simp [residual,gain]
  | succ m ih => rw [residual,gain,ih,pow_zero,pow_succ (-1:ℝ)];ring

theorem even (d X : ℕ) (r : ℝ) :
    estimate (2*d) r X - ((Soft.twins X).card:ℝ) = debt (2*d) r X / gain (2*d) := by
  have p : 0 < gain (2*d) := zero_lt_one.trans_le (gain_ge _)
  rw [estimate,normalize,pow_mul]
  norm_num
  rw [div_sub' p.ne',div_left_inj' p.ne']
  simp only [expansion,Soft.twins,←sum_boole,Finset.mul_sum,←sum_sub_distrib,debt]
  apply sum_congr rfl
  intro y _
  split
  next h => rw [cardFactors_apply_prime h,Nat.sub_self,pow_zero,signs,pow_mul];norm_num
  next => ring

theorem caps {r R : ℝ} {X : ℕ} (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    {P : ℝ} (p : ((primes X).card:ℝ) ≤ P) (m : ℕ) :
    0 ≤ debt m r X / gain m ∧ debt m r X / gain m ≤
       miss m R * (P - ((Soft.twins X).card:ℝ)) := by
  have g := zero_lt_one.trans_le (gain_ge m)
  have l : (Soft.twins X).card ≤ (primes X).card := card_le_card (filter_subset _ _)
  have v : miss m r ≤ miss m R := div_le_div_of_nonneg_right (pow_le_pow_left₀ a b _) (by positivity)
  have t := a.trans b
  refine ⟨div_nonneg (debt_nonnegative a _ _) g.le,le_trans ?_ (mul_le_mul v
    (sub_le_sub p (le_refl ((Soft.twins X).card:ℝ))) (sub_nonneg.mpr (Nat.cast_le.mpr l))
    (by unfold miss;positivity))⟩
  have h := total_price a (b.trans c) zero_le_one m X
  simp only [mul_one,Soft.mass,Tail.total,one_pow,sum_const,nsmul_eq_mul] at h
  unfold miss
  field_simp
  linarith only [h]

theorem section_error {r δ : ℝ} {X m : ℕ} {f : ℝ → ℝ} (e : accurate X m r δ f)
    {i j : ℕ} (v : i+j ≤ m) :
    |extrapolate f j (r / 2^i) - estimate j (r / 2^i) X| ≤ sensitivity j * δ := by
  apply propagated
  intro k l
  rw [div_div,←pow_add]
  exact e (i+k) (by omega)

#print axioms even
#print axioms caps

end
end GapTwo.Lift
