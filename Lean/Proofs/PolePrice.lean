module
public import PoleLaplace
public import RampStep

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

def U : ℝ := 44.832598
def h : ℝ := 0.35
def r : ℝ := 0.056001620758
def s : ℝ := 2.0381275
def eps : ℝ := 0.0015940944
def C : ℝ := 1.320324

theorem h0 : 0 < h := by norm_num [h]
theorem U0 : 0 < U := by norm_num [U]

def factor (t : ℝ) :=
  (1+eps*exp (-t/8))*(U+t-s+r*exp (-t/8))/(U+t)^3
def cut (t : ℝ) := ramp (43.399+t)

theorem fcont {L : ℝ} : ContinuousOn factor (Icc 0 L) := by
  intro t ht
  have := ht.1
  have := U0
  unfold factor
  fun_prop (disch:=positivity)

theorem cutcont : Continuous cut := by
  unfold cut ramp cubic stage
  fun_prop

theorem base :
    Dominates (fun t => (v U t)^2 - s*(v U t)^3)
      (fun t => -v U t + s/2*(v U t)^2) := by
  intro t ht
  have hv : 0 < v U t := by unfold v; have := U0; positivity
  have hx : s/2 * v U t ≤ 1 := by
    rw [v,← div_eq_mul_inv]
    apply (div_le_iff₀ (by have := U0; positivity)).mpr
    norm_num [s,U]
    linarith
  refine ⟨⟨_,(diff_v U0 ht).neg.add ((diff_pv U0 ht (j:=2) (by decide)).const_mul (s/2)),?_⟩,?_⟩
  · norm_num
    exact le_of_eq (by ring)
  · linarith only [mul_le_mul_of_nonneg_right hx hv.le]

def primitive (t : ℝ) :=
  -v U t + s/2*(v U t)^2 + eps * majorant second 8 U t +
    (r-eps*s) * majorant third 8 U t + eps*r * majorant third 4 U t

theorem compare : Dominates factor primitive := by
  have he : 0 ≤ eps := by norm_num [eps]
  have hr : 0 ≤ r-eps*s := by norm_num [r,eps,s]
  have hc : 0 ≤ eps*r := by norm_num [r,eps]
  have i := ((base.add ((laplace (by decide) second (a:=8) (by norm_num) U0).scale he)).add
    ((laplace (by decide) third (a:=8) (by norm_num) U0).scale hr)).add
    ((laplace (by decide) third (a:=4) (by norm_num) U0).scale hc)
  intro t ht
  obtain ⟨⟨k,hk,le⟩,hp⟩ := i t ht
  refine ⟨⟨k,hk,le_of_eq_of_le ?_ le⟩,hp⟩
  have hu := U0
  have eq : exp (-t/4) = exp (-t/8)*exp (-t/8) := by rw [← exp_add]; congr 1; ring
  simp only [eq]
  unfold factor v
  field_simp
  ring

theorem uncut {L : ℝ} (hl : 0 ≤ L) :
    (∫ t in (0:ℝ)..L, factor t) ≤ -primitive 0 :=
  compare.integral hl fcont

theorem before_ramp :
    8*C*(-primitive 0) ≤ 0.230329709593091 := by
  norm_num [primitive,majorant,second,third,make,qt,v,C,U,s,r,eps]

#print axioms uncut
#print axioms before_ramp

end
end PrimeWindows.Brun.Pole
