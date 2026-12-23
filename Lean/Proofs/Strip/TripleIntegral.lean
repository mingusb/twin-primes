module
public import Strip.TripleRegion

@[expose] public section


/-! Price for the second factor. A fixed outer interval absorbs the
moving endpoints, including the repeated prime at the lower endpoint. -/
namespace Strip.Triple
open Real Finset Filter Classical
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def reciprocal (a u : ℝ) := 1 / (a-u)
def primitive (a u : ℝ) := (log u-log (a-u))/a
def area (a l h : ℝ) := primitive a h - primitive a l
def charge (t : ℝ) := (log (1-2*t)-log t)/(1-t)

theorem integral_value {l h a : ℝ} (lp : 0 < l) (le : l < h) (ah : h < a) :
    (∫ u in l..h, reciprocal a u/u) = area a l h := by
  have ap := lp.trans (le.trans ah)
  have pos (x : ℝ) (hx : x ∈ Set.uIcc l h) : 0 < x ∧ 0 < a-x := by
    rw [Set.uIcc_of_le le.le] at hx
    exact ⟨lp.trans_le hx.1,sub_pos.mpr (hx.2.trans_lt ah)⟩
  have der (x : ℝ) (hx : x ∈ Set.uIcc l h) :
      HasDerivAt (primitive a) (reciprocal a x / x) x := by
    obtain ⟨xp,xq⟩ := pos x hx
    have d := ((hasDerivAt_id' x).const_sub a).log xq.ne'
    have eq : reciprocal a x/x = (1/x - -1/(a-x))/a := by
      unfold reciprocal
      field_simp
      ring
    rw [eq]
    exact (((hasDerivAt_id' x).log xp.ne').sub d).div_const a
  have ct : ContinuousOn (fun x => reciprocal a x/x) (Set.uIcc l h) := by
    intro x hx
    obtain ⟨xp,xq⟩ := pos x hx
    apply ContinuousAt.continuousWithinAt
    unfold reciprocal
    fun_prop (disch := positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt der ct.intervalIntegrable

def partialSum (X : ℕ) (a l h : ℝ) :=
  ∑ r ∈ band X l h, reciprocal a (atLog X r) / r

theorem fixed {l h a : ℝ} (lp : 0 < l) (le : l < h) (ah : h < a) :
    Tendsto (fun X => partialSum X a l h) atTop (𝓝 (area a l h)) := by
  have ct : ContinuousOn (reciprocal a) (Set.Icc l h) := by
    intro t ht
    have p := sub_pos.mpr (ht.2.trans_lt ah)
    apply ContinuousAt.continuousWithinAt
    unfold reciprocal
    fun_prop (disch := positivity)
  rw [← integral_value lp le ah]
  exact (tendsto_weightedPrimeReciprocalLogSum lp le ct).comp y_top

def outer (t δ : ℝ) := area (1-t-2*δ) (t-δ) (maxU t+δ)
theorem center (t : ℝ) : outer t 0 = charge t := by
  unfold outer area primitive charge maxU
  rw [mul_zero,sub_zero,sub_zero,add_zero,show 1-t-(1-t)/2=(1-t)/2 by ring,
    show 1-t-t=1-2*t by ring]
  ring

variable {t η : ℝ}
theorem smooth (ht : t ∈ Set.Icc L H) :
    ContinuousAt (outer t) 0 ∧ ContinuousAt charge t := by
  obtain ⟨l,h⟩ := ht
  unfold L at l
  unfold H at h
  unfold outer area primitive maxU charge
  constructor <;> fun_prop (disch := linarith)

theorem choose (ht : t ∈ Set.Icc L H) (hp : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/24 ∧ outer t δ < charge t + η/3 ∧
    ∀ y ∈ Set.Ioo (t-δ) (t+δ), charge t < charge y + η/3 := by
  have c : ∀ᶠ d in 𝓝[>] (0:ℝ), outer t d < charge t + η/3 :=
    ((smooth ht).1.continuousWithinAt (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by rw [center];linarith))
  have r : ∀ᶠ x in 𝓝 t, charge t - η/3 < charge x :=
    (smooth ht).2.eventually (lt_mem_nhds (by linarith))
  obtain ⟨k,hk,u⟩ := Metric.eventually_nhds_iff.mp r
  have small : ∀ᶠ d in 𝓝[>] (0:ℝ), d < min k (1/24) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,dp,ds,e⟩ := (pos.and (small.and c)).exists
  obtain ⟨dk,dm⟩ := lt_min_iff.mp ds
  refine ⟨d,dp,dm,e,?_⟩
  intro y hy
  have h : dist y t < k := by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hy.1,hy.2]
  linarith [u h]

#print axioms fixed
end
end Strip.Triple
