module
public import Strip.TripleSub

@[expose] public section

/-! Bound the transformed integral by integrating a polynomial with an
explicit two-sided remainder. All coefficients are rational. -/
namespace Strip.Triple
open Real Finset Filter Classical
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def coeff : ℕ → ℝ
| 0 => 0
| n+1 => coeff n + (1 - (-1:ℝ)^(n+1))/((n:ℝ)+1)
def approx (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, coeff (i+1)*x^(i+1)
def poly (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, x^(i+1)/((i:ℝ)+1)

theorem division (n : ℕ) (x : ℝ) :
    (1-x)*approx n x + coeff n*x^(n+1) = poly n x-poly n (-x) := by
  induction n with
  | zero => simp [approx,poly,coeff]
  | succ n ih =>
    rw [show approx (n+1) x = approx n x + coeff (n+1)*x^(n+1) by
        simp only [approx,sum_range_succ],
      show poly (n+1) x = poly n x + x^(n+1)/(↑n+1) by simp only [poly,sum_range_succ],
      show poly (n+1) (-x) = poly n (-x) + (-x)^(n+1)/(↑n+1) by
        simp only [poly,sum_range_succ]]
    rw [coeff,show -x = (-1:ℝ)*x by ring,mul_pow]
    rw [show (poly n x + x^(n+1)/(↑n+1)) -
        (poly n (-1*x)+(-1)^(n+1)*x^(n+1)/(↑n+1)) =
        (poly n x - poly n (-x)) + (1-(-1:ℝ)^(n+1))/(↑n+1)*x^(n+1) by
      rw [neg_one_mul];ring,← ih]
    ring

theorem remainder {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/4)) (n : ℕ) :
    |log ((1+x)/(1-x))-(poly n x-poly n (-x))| ≤ 4*x^(n+1) := by
  obtain ⟨p,q⟩ := hx
  have y : |x| < 1 := by rw [abs_of_nonneg p];linarith
  have a := Real.abs_log_sub_add_sum_range_le y n
  have b := Real.abs_log_sub_add_sum_range_le (x:=-x) (by rwa [abs_neg]) n
  rw [abs_neg,sub_neg_eq_add,abs_of_nonneg p] at b
  rw [abs_of_nonneg p] at a
  have r : x^(n+1)/(1-x) ≤ 2*x^(n+1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg p (n+1)) (show 0 ≤ 1/2-x by linarith)]
  rw [Real.log_div (by linarith) (by linarith)]
  unfold poly
  obtain ⟨a₁,a₂⟩ := abs_le.mp (a.trans r)
  obtain ⟨b₁,b₂⟩ := abs_le.mp (b.trans r)
  rw [abs_le]
  constructor <;> linarith

theorem point {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/4)) :
    |profile x-approx 20 x| ≤ 12*x^21 := by
  have c : |coeff 20| ≤ 5 := by norm_num [coeff]
  have s := division 20 x
  have h := remainder hx 20
  rw [show 20+1=21 by rfl] at s h
  have p := hx.1
  have q := hx.2
  have r : 0 < 1-x := by linarith
  have t := mul_le_mul_of_nonneg_right c (pow_nonneg p 21)
  rw [← abs_of_nonneg (pow_nonneg p 21),←abs_mul] at t
  rw [abs_of_nonneg (pow_nonneg p 21)] at t
  have u := abs_le.mp t
  have v := abs_le.mp h
  have k : 9*x^21 ≤ 12*x^21*(1-x) := by
    nlinarith [mul_nonneg (pow_nonneg p 21) (show 0 ≤ 1/4-x by linarith)]
  rw [profile,show log ((1+x)/(1-x))/(1-x)-approx 20 x = (log ((1+x)/(1-x))-(1-x)*approx 20 x)/(1-x) by field_simp, abs_div,abs_of_pos r,div_le_iff₀ r]
  refine le_trans ?_ k
  rw [abs_le]
  constructor <;> linarith [u.1,u.2,v.1,v.2]

def priceSum (n : ℕ) :=
  ∑ i ∈ range n, coeff (i+1)*(1/4:ℝ)^(i+2)/(↑i+2)

theorem integral_price (n : ℕ) :
    (∫ x in (0:ℝ)..1/4, approx n x) = priceSum n := by
  have h (i : ℕ) (_ : i ∈ range n) :
      IntervalIntegrable (fun x : ℝ => coeff (i+1)*x^(i+1)) MeasureTheory.volume 0 (1/4) :=
    (by fun_prop : Continuous (fun x : ℝ => coeff (i+1)*x^(i+1))).intervalIntegrable _ _
  unfold approx priceSum
  rw [intervalIntegral.integral_finsetSum h]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega)]
  push_cast
  ring

theorem enclosed :
    0.3048057866006 < 4*mass ∧ 4*mass < 0.3048057866013 := by
  have h : IntervalIntegrable (approx 20) MeasureTheory.volume 0 (1/4) := by
    apply Continuous.intervalIntegrable
    unfold approx
    fun_prop
  have e : IntervalIntegrable (fun x : ℝ => 12*x^21) MeasureTheory.volume 0 (1/4) :=
    (by fun_prop : Continuous (fun x : ℝ => 12*x^21)).intervalIntegrable _ _
  have u : (0:ℝ) ≤ 1/4 := by norm_num
  have c : IntervalIntegrable profile MeasureTheory.volume 0 (1/4) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le u]
    exact profile_ct
  have lo := intervalIntegral.integral_mono_on u (h.sub e) c (by
    intro x hx
    linarith [(abs_le.mp (point hx)).1])
  have hi := intervalIntegral.integral_mono_on u c (h.add e) (by
    intro x hx
    linarith [(abs_le.mp (point hx)).2])
  rw [intervalIntegral.integral_sub h e,integral_price,intervalIntegral.integral_const_mul,
    integral_pow] at lo
  rw [intervalIntegral.integral_add h e,integral_price,intervalIntegral.integral_const_mul,
    integral_pow] at hi
  have price : 0.07620144665022 < priceSum 20 ∧ priceSum 20 < 0.07620144665024 := by
    norm_num [priceSum,Finset.sum_range_succ,coeff]
  rw [converted]
  norm_num at lo hi
  constructor <;> linarith [price.1,price.2]

#print axioms enclosed

theorem explicit : ∀ᶠ X : ℕ in atTop,
    ((target X).card:ℝ) ≤ 0.304805786602 * forecast X := by
  have p : 4*mass < 0.304805786602 := by linarith only [enclosed.2]
  have h := upper _ (sub_pos.mpr p)
  rwa [add_sub_cancel] at h

#print axioms explicit

end
end Strip.Triple
