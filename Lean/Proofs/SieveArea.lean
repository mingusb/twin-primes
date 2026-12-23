module
public import SieveLog
public import PairBand

@[expose] public section


/-! Integrate a polynomial lower bound for Ibarra (10.1) on a
linear stretch R(t)=a-bt. No numerical quadrature is assumed. -/
namespace PrimeWindows.Benchmark.SieveDigits
open Real MeasureTheory Set
noncomputable section

open PairBand

def factor (a b t : ℝ) := 1-0.326/(a-b*t)

def rate (t : ℝ) := log ((R t-0.163)/0.163)/(t * R t)

def saved (c : List ℝ) (a b t : ℝ) :=
  value c 0 (factor a b t) * (0.326*b/(a-b*t)^2)

def Good (a : ℝ) (c : List ℝ) :=
  ∀ z : ℝ, 0 ≤ z → value c 0 z * (a-0.326-a*z) ≤ odds z

theorem log_saving {a b t : ℝ} (pos : 0 < t) (eq : R t = a-b*t)
    (size : 0.326 ≤ a-b*t) (c : List ℝ) (h : Good a c) :
    saved c a b t ≤ rate t := by
  have ap : 0 < a-b*t := by linarith
  have u : 0 ≤ factor a b t := sub_nonneg.mpr ((div_le_one ap).mpr size)
  have z : factor a b t < 1 := sub_lt_self _ (by positivity)
  have r : (1+factor a b t)/(1-factor a b t) = (a-b*t-0.163)/0.163 := by
    unfold factor
    rw [sub_sub_cancel]
    field_simp
    ring
  have v : 0.326*b/(a-b*t)^2*(t*(a-b*t)) = a-0.326-a*factor a b t := by
    unfold factor
    field_simp
    ring
  unfold saved rate
  rw [eq,le_div_iff₀ (by positivity),mul_assoc,v,← r]
  exact (h _ u).trans (odds_le u z)

theorem composed {a b t : ℝ} (c : List ℝ) (p : 0 < a-b*t) :
    HasDerivAt (fun y => -prim c 0 (factor a b y)) (saved c a b t) t := by
  have l := (((hasDerivAt_id' t).const_mul b).const_sub a)
  have d := ((hasDerivAt_const t (0.326:ℝ)).div l p.ne').const_sub 1
  have w : HasDerivAt (factor a b) (-(0.326*b/(a-b*t)^2)) t := by
    unfold factor
    convert d using 1
    ring
  have z := ((derivative c (factor a b t) 0).comp t w).neg
  unfold saved
  convert z using 1
  · rfl
  · ring

set_option maxHeartbeats 900000 in
theorem integrated {a b l u : ℝ} (c : List ℝ) (ok : Good a c)
    (ord : l ≤ u) (valid : ∀ t ∈ Icc l u, 0 < t ∧ R t = a-b*t ∧ 0.326 ≤ a-b*t) :
    IntervalIntegrable rate volume l u ∧
    prim c 0 (factor a b l) - prim c 0 (factor a b u) ≤ ∫ t in l..u, rate t := by
  have bounds (x : ℝ) (h : x ∈ uIcc l u) := valid x ((uIcc_of_le ord) ▸ h)
  have p (x : ℝ) (h : x ∈ uIcc l u) : 0 < a-b*x :=
    lt_of_lt_of_le (by norm_num) (bounds x h).2.2
  have g : IntervalIntegrable (saved c a b) volume l u := by
    have lin : ContinuousOn (fun x : ℝ => a-b*x) (uIcc l u) := by fun_prop
    have f : ContinuousOn (factor a b) (uIcc l u) := by
      unfold factor
      exact continuousOn_const.sub (continuousOn_const.div lin (fun x h => (p x h).ne'))
    have h : ContinuousOn (saved c a b) (uIcc l u) :=
      ((cont c 0).comp_continuousOn f).mul
        (continuousOn_const.div (lin.pow 2) fun x m => pow_ne_zero 2 (p x m).ne')
    exact h.intervalIntegrable
  have r : IntervalIntegrable rate volume l u := by
    have y : Continuous PairBand.R := by unfold R; fun_prop
    have w : ContinuousOn rate (uIcc l u) := by
      unfold rate
      have den : ContinuousOn (fun x => x * PairBand.R x) (uIcc l u) := (continuous_id.mul y).continuousOn
      have num : ContinuousOn (fun x => (PairBand.R x-0.163)/0.163) (uIcc l u) := by fun_prop
      refine (num.log ?_).div den ?_
      · intro x m
        obtain ⟨_,e,h⟩ := bounds x m
        have h' : 0 < PairBand.R x - 0.163 := by linarith
        exact div_ne_zero h'.ne' (by norm_num)
      · intro x m
        exact mul_ne_zero (bounds x m).1.ne' (show PairBand.R x ≠ 0 by rw [(bounds x m).2.1]; exact (p x m).ne')
    exact w.intervalIntegrable
  have cmp := intervalIntegral.integral_mono_on ord g r fun t ht =>
    log_saving (valid t ht).1 (valid t ht).2.1 (valid t ht).2.2 c ok
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => composed c (p x hx)) g] at cmp
  exact ⟨r,by linarith only [cmp]⟩

#print axioms integrated

end
end PrimeWindows.Benchmark.SieveDigits
