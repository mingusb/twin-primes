module
public import PairTangent

@[expose] public section


/-! Numerical search may choose the subdivision. Lean proves each cell
from the original integrand and exact rational endpoints. -/
namespace Calculator.PairGrid
open PrimeWindows PrimeWindows.PairBand MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

def fee (a b c : ℝ) := 0.0175/(a*b*c)
def plane (a b c j k : ℝ) (x : ℝ × ℝ) :=
  fee a b c * (4 - x.1/a - x.2/b - (j+k*x.1-x.2)/c)

theorem support {a b c j k : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (line : ∀ t : ℝ, R t ≤ j+k*t)
    (x : ℝ × ℝ) (h : x ∈ region) : plane a b c j k x ≤ integrand x := by
  obtain ⟨t,u⟩ := x
  have ht : T t := h.1
  have hu : U u := h.2
  have ta : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have ub : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have rc : 0 < R t-u := by linarith only [(span ht).1,hu.2]
  have cc : 0 < j+k*t-u := by linarith only [line t,rc]
  have s := PairTangent.tangent (a:=t/a) (b:=u/b) (c:=(j+k*t-u)/c)
    (by positivity) (by positivity) (by positivity)
  apply le_trans (b:=0.0175 / (t*u*(j+k*t-u)))
  · apply (le_div_iff₀ (by positivity)).mpr
    unfold plane fee
    simp only
    convert (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 0.0175)) using 1 <;> ring
  · exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (mul_pos ta ub) rc)
      (mul_le_mul_of_nonneg_left (show R t-u ≤ j+k*t-u by linarith only [line t]) (by positivity))

def box (l r u v : ℝ) := Icc l r ×ˢ Icc u v
def cell (l r u v : ℝ) := ∫ z in box l r u v, integrand z ∂(volume.prod volume)
theorem small {l r u v : ℝ} (hl : 0.24589 ≤ l) (hr : r ≤ 0.264)
    (hu : 0.12313 ≤ u) (hv : v ≤ 0.163) : box l r u v ⊆ region :=
  fun _ h => ⟨⟨hl.trans h.1.1,h.1.2.trans hr⟩,⟨hu.trans h.2.1,h.2.2.trans hv⟩⟩

theorem cost_int {l r u v : ℝ} (sub : box l r u v ⊆ region) :
    IntegrableOn integrand (box l r u v) (volume.prod volume) := by
  have k : IsCompact region := isCompact_Icc.prod isCompact_Icc
  have c : ContinuousOn integrand region := by
    unfold integrand
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · have cn : Continuous (fun x : ℝ × ℝ => x.1*x.2*(R x.1-x.2)) := by
        unfold R
        fun_prop
      exact cn.continuousOn
    · exact fun x h => (denominator h.1 h.2).1.ne'
  exact (c.integrableOn_compact k).mono_set sub

theorem mean {l r u v : ℝ} (x : l ≤ r) (y : u ≤ v) (A B C : ℝ) :
    ∫ z in box l r u v, (A*z.1+(B*z.2+C)) ∂(volume.prod volume) =
      (r-l)*(v-u)*(A*((l+r)/2)+(B*((u+v)/2)+C)) := by
  have h : IsCompact (box l r u v) := isCompact_Icc.prod isCompact_Icc
  have i : IntegrableOn (fun z : ℝ × ℝ => A*z.1+(B*z.2+C)) (box l r u v) (volume.prod volume) :=
    (show Continuous (fun z : ℝ × ℝ => A*z.1+(B*z.2+C)) by fun_prop).continuousOn.integrableOn_compact h
  unfold box at *
  rw [setIntegral_prod _ i]
  have g (t : ℝ) : ∫ s in Icc u v, (A*t+(B*s+C)) =
      ((v-u)*A)*t + (v-u)*(B*((u+v)/2)+C) := by
    simp_rw [show ∀ s, A*t+(B*s+C) = B*s+(A*t+C) from fun s => by ring]
    rw [PairTangent.lin_int _ _ _ _ y]
    ring
  simp only [g]
  rw [PairTangent.lin_int _ _ _ _ x]
  ring

def bill (l r u v j k : ℝ) := (r-l)*(v-u)*
  fee ((l+r)/2) ((u+v)/2) (j+k*((l+r)/2)-(u+v)/2)

theorem cell_floor {l r u v j k : ℝ} (x : l ≤ r) (y : u ≤ v)
    (sub : box l r u v ⊆ region) (line : ∀ t : ℝ, R t ≤ j+k*t)
    (ha : 0 < (l+r)/2) (hb : 0 < (u+v)/2) (hc : 0 < j+k*((l+r)/2)-(u+v)/2) :
    bill l r u v j k ≤ cell l r u v := by
  let a := (l+r)/2
  let b := (u+v)/2
  let c := j+k*a-b
  have h : IsCompact (box l r u v) := isCompact_Icc.prod isCompact_Icc
  have f : Continuous (plane a b c j k) := by unfold plane; fun_prop
  apply le_trans _ (setIntegral_mono_on (f.continuousOn.integrableOn_compact h)
    (cost_int sub) h.measurableSet (fun z hz => support ha hb hc line z (sub hz)))
  let A := fee a b c*(-1/a-k/c)
  let B := fee a b c*(-1/b+1/c)
  let C := fee a b c*(4-j/c)
  have eq : plane a b c j k = fun z : ℝ × ℝ => A*z.1+(B*z.2+C) := by
    funext z; unfold plane A B C; ring
  rw [eq,mean x y]
  change (r-l)*(v-u)*fee a b c ≤ (r-l)*(v-u)*(A*a+(B*b+C))
  have hh : A*a+(B*b+C) = fee a b c := by
    have s : c = j+k*a-b := rfl
    have za : a ≠ 0 := ha.ne'
    have zb : b ≠ 0 := hb.ne'
    have zc : c ≠ 0 := hc.ne'
    unfold A B C
    field_simp
    rw [s]
    ring
  rw [hh]

def strip (u v : ℝ) (x : ℝ) := ∫ y in Icc u v, integrand (x,y)
theorem as_it {l r u v : ℝ} (s : box l r u v ⊆ region) (x : l ≤ r) :
    cell l r u v = ∫ t in l..r, strip u v t := by
  unfold cell strip
  rw [intervalIntegral.integral_of_le x,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_prod integrand (cost_int s)

theorem ii {l r u v : ℝ} (s : box l r u v ⊆ region) (x : l ≤ r) :
    IntervalIntegrable (strip u v) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le x]
  have c := cost_int s
  unfold IntegrableOn box at c
  rw [← Measure.prod_restrict] at c
  exact c.integral_prod_left

theorem slice {l m r u v : ℝ} (x : l ≤ m) (y : m ≤ r) (s : box l r u v ⊆ region) :
    cell l r u v = cell l m u v + cell m r u v := by
  have a : box l m u v ⊆ region := fun _ h => s ⟨⟨h.1.1,h.1.2.trans y⟩,h.2⟩
  have b : box m r u v ⊆ region := fun _ h => s ⟨⟨x.trans h.1.1,h.1.2⟩,h.2⟩
  rw [as_it s (x.trans y),as_it a x,as_it b y,
    intervalIntegral.integral_add_adjacent_intervals (ii a x) (ii b y)]

theorem sliceY {l r u m v : ℝ} (a : l ≤ r) (x : u ≤ m) (y : m ≤ v)
    (s : box l r u v ⊆ region) :
    cell l r u v = cell l r u m + cell l r m v := by
  have h : box l r u m ⊆ region := fun _ z => s ⟨z.1,⟨z.2.1,z.2.2.trans y⟩⟩
  have g : box l r m v ⊆ region := fun _ z => s ⟨z.1,⟨x.trans z.2.1,z.2.2⟩⟩
  rw [as_it s a,as_it h a,as_it g a,← intervalIntegral.integral_add (ii h a) (ii g a)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le a]
  intro t ht
  have c : ContinuousOn (fun z => integrand (t,z)) (Icc u v) := by
    unfold integrand
    have p : Continuous (fun z : ℝ => t*z*(R t-z)) :=
      (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
    refine ContinuousOn.div continuousOn_const p.continuousOn ?_
    intro z hz
    have ok := s (show (t,z) ∈ box l r u v from ⟨ht,hz⟩)
    exact (denominator ok.1 ok.2).1.ne'
  have p := (c.mono (Icc_subset_Icc_right y)).intervalIntegrable_of_Icc x (μ:=volume)
  have q := (c.mono (Icc_subset_Icc_left x)).intervalIntegrable_of_Icc y (μ:=volume)
  have e := intervalIntegral.integral_add_adjacent_intervals p q
  rw [intervalIntegral.integral_of_le x, intervalIntegral.integral_of_le y,
    intervalIntegral.integral_of_le (x.trans y),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at e
  exact e.symm

theorem left (t : ℝ) : R t ≤ 0.5 + (-0.5)*t := by
  exact (min_le_left _ _ : R t ≤ (1-t)/2).trans (by linarith)
theorem right (t : ℝ) : R t ≤ 1 + (-2.5)*t := by
  exact (min_le_right _ _ : R t ≤ 1-5*t/2).trans (by linarith)

#print axioms sliceY
#print axioms cell_floor

end
end Calculator.PairGrid
