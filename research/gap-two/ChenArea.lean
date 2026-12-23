import ChenLog

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
noncomputable section

variable {t : ℝ}

/-- Outer box for the two smaller factors q,r in the exceptional triple.
The lower endpoint of the r-band is fixed, even as q varies. -/
def box (t d : ℝ) := area (1-t-2*d) H (maxU t+d)

def tangent (t : ℝ) := Poly.majorant t

theorem box_lt (h : t ∈ Set.Icc 0.1 H) : box t 0 < tangent t := by
  have u := h.2
  unfold H at u
  have p : 0 < 1-t := by linarith
  have q : 0 < 1-t-1/3 := by linarith
  have g := log_curve h
  rw [show 2-3*t = (1-t-1/3)/(1/3) by ring,Real.log_div q.ne' (by norm_num)] at g
  unfold box tangent area primitive maxU H Poly.majorant
  rw [mul_zero,sub_zero,add_zero,show 1-t-(1-t)/2=(1-t)/2 by ring,sub_self,zero_div]
  field_simp
  rw [show (3*(1-t)-1)/3 = 1-t-1/3 by ring]
  linarith only [g]

theorem surround (h : t ∈ Set.Icc 0.1 H) :
    ∃ d : ℝ, 0 < d ∧ d < 1/24 ∧ ∃ z, box t d < z ∧
    ∀ y ∈ Set.Ioo (t-d) (t+d), z < tangent y := by
  have u := h.2
  unfold H at u
  have c : ContinuousAt (box t) 0 := by
    unfold box area primitive maxU H
    fun_prop (disch := linarith)
  have r : ContinuousAt tangent t := by
    unfold tangent Poly.majorant Poly.P
    fun_prop (disch := linarith)
  obtain ⟨z,b,a⟩ := exists_between (box_lt h)
  have l := (c.continuousWithinAt (s:=Set.Ioi 0)).eventually (gt_mem_nhds b)
  obtain ⟨k,hk,m⟩ := Metric.eventually_nhds_iff.mp (r.eventually (lt_mem_nhds a))
  have s : ∀ᶠ d in 𝓝[>] (0:ℝ), d < min k (1/24) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  have g : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,j,e,v⟩ := (g.and (s.and l)).exists
  obtain ⟨dk,dm⟩ := lt_min_iff.mp e
  refine ⟨d,j,dm,z,v,?_⟩
  intro y hy
  exact m (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hy.1,hy.2])

theorem outer_price : (∫ t in (0.1:ℝ)..H, tangent t/t) < 0.49101 :=
  Poly.outer_integral

#print axioms box_lt
#print axioms surround
#print axioms outer_price
end
end GapTwo.Chen
