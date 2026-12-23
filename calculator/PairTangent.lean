import Export

/-! Reprice the omitted rectangle with a linear lower bound.  The value
at the centre integrates exactly, since the affine terms have zero mean.
No new distribution hypothesis is used in this comparison. -/
namespace Calculator.PairTangent
open PrimeWindows PrimeWindows.PairBand MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5400

/-- Four-term AM-GM, with a signed fourth term allowed. -/
theorem tangent {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (4-a-b-c)*(a*b*c) ≤ 1 := by
  let d := 4-a-b-c
  change d * (a*b*c) ≤ 1
  by_cases hd : 0 ≤ d
  · have h₁ : a*b ≤ ((a+b)/2)^2 := by linarith [sq_nonneg (a-b)]
    have h₂ : c*d ≤ ((c+d)/2)^2 := by linarith [sq_nonneg (c-d)]
    have h₃ : (a+b)/2*((c+d)/2) ≤ 1 := by
      unfold d
      nlinarith [sq_nonneg (a+b-2)]
    calc
      d * (a*b*c) = a*b*(c*d) := by ring
      _ ≤ ((a+b)/2)^2 * ((c+d)/2)^2 :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = ((a+b)/2*((c+d)/2))^2 := (mul_pow _ _ _).symm
      _ ≤ 1 := by nlinarith [sq_nonneg (a+b),show 0 ≤ (a+b)/2*((c+d)/2) by positivity]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (by positivity)) zero_le_one

def x0 : ℝ := 0.254945
def y0 : ℝ := 0.143065
def z0 : ℝ := 0.2195725
def price : ℝ := 0.0175/(x0*y0*z0)
def plane (x : ℝ × ℝ) := price * (4 - x.1/x0 - x.2/y0 - (1-5*x.1/2-x.2)/z0)

theorem below (x : ℝ × ℝ) (h : x ∈ region) : plane x ≤ integrand x := by
  obtain ⟨t,u⟩ := x
  have ht : T t := h.1
  have hu : U u := h.2
  have ta : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have ub : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have rc : 0 < R t-u := by linarith only [(span ht).1,hu.2]
  have cap : R t ≤ 1-5*t/2 := min_le_right _ _
  have cc : 0 < 1-5*t/2-u := by linarith
  have b := tangent (a:=t/x0) (b:=u/y0) (c:=(1-5*t/2-u)/z0)
    (by unfold x0; positivity) (by unfold y0; positivity) (by unfold z0; positivity)
  apply le_trans (b:=0.0175 / (t*u*(1-5*t/2-u)))
  · apply (le_div_iff₀ (by positivity)).mpr
    unfold plane price
    simp only
    convert (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 0.0175)) using 1 <;> ring
  · exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (mul_pos ta ub) rc)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem lin_int (a b c d : ℝ) (h : a ≤ b) :
    ∫ x in Icc a b, (c*x+d) = (b-a)*(c*((a+b)/2)+d) := by
  have lin : IntegrableOn (fun x : ℝ => c*x) (Icc a b) volume :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have cst : IntegrableOn (fun _ : ℝ => d) (Icc a b) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add lin cst,integral_const_mul,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr h),smul_eq_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h,integral_id]
  ring

/-- The average of an affine minorant is its value at the midpoint. -/
theorem mean (A B C : ℝ) :
    ∫ x in region, (A*x.1+(B*x.2+C)) ∂(volume.prod volume) =
      (0.264-0.24589)*(0.163-0.12313)*(A*x0+(B*y0+C)) := by
  have k : IsCompact region := isCompact_Icc.prod isCompact_Icc
  have i : IntegrableOn (fun x : ℝ × ℝ => A*x.1+(B*x.2+C)) region (volume.prod volume) :=
    (show Continuous (fun x : ℝ × ℝ => A*x.1+(B*x.2+C)) by fun_prop).continuousOn.integrableOn_compact k
  unfold region at *
  rw [setIntegral_prod _ i]
  have g (t : ℝ) : ∫ u in Icc (0.12313:ℝ) 0.163, (A*t+(B*u+C)) =
      ((0.163-0.12313)*A)*t + (0.163-0.12313)*(B*y0+C) := by
    simp_rw [show ∀ u, A*t+(B*u+C) = B*u+(A*t+C) from fun u => by ring]
    rw [lin_int _ _ _ _ (by norm_num)]
    unfold y0
    ring
  simp only [g]
  rw [lin_int _ _ _ _ (by norm_num)]
  unfold x0
  ring

theorem price_floor : 0.001577774344161425 < saving := by
  have k : IsCompact region := isCompact_Icc.prod isCompact_Icc
  have c : ContinuousOn integrand region := by
    unfold integrand
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · have cn : Continuous (fun x : ℝ × ℝ => x.1*x.2*(R x.1-x.2)) := by
        unfold R
        fun_prop
      exact cn.continuousOn
    · exact fun x h => (denominator h.1 h.2).1.ne'
  have a : Continuous plane := by unfold plane; fun_prop
  have h := setIntegral_mono_on (a.continuousOn.integrableOn_compact k)
    (c.integrableOn_compact (μ:=volume.prod volume) k) k.measurableSet below
  apply lt_of_lt_of_le _ h
  let A := price*(-1/x0+(5/2)/z0)
  let B := price*(-1/y0+1/z0)
  let C := price*(4-1/z0)
  have eq : plane = fun x : ℝ × ℝ => A*x.1+(B*x.2+C) := by
    funext x; unfold plane A B C; ring
  rw [eq,mean]
  norm_num [A,B,C,price,x0,y0,z0]

open PrimeWindows.Benchmark PrimeWindows.Benchmark.Overlap SieveDigits Real Filter

theorem ceiling : Overlap.cap K PairBand.saving < 3.185808681041272 := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg, one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  norm_num [Overlap.cap,K]
  linarith only [l,area_floor,price_floor]

theorem transfer (t : CountLimit (Overlap.cap K PairBand.saving)) :
    CountLimit 3.185808681041272 := by
  intro ε p
  filter_upwards [t ε p] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (add_le_add ceiling.le le_rfl) (forecast_ge x))

#print axioms price_floor
#print axioms ceiling
#print axioms transfer

end
end Calculator.PairTangent
