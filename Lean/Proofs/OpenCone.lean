module
public import ChenSimplex

@[expose] public section


namespace Calculator.Cone
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1200000


abbrev V (n : ℕ) := Fin n → ℝ
def base (n : ℕ) (h : ℝ) : Set (V n) := {x | (∀ j, 0 < x j) ∧ ∑ j, x j < h}
def linear {n : ℕ} (c : ℝ) (d : V n) (x : V n) := c + ∑ j, d j * x j

theorem open_base (n : ℕ) (h : ℝ) : IsOpen (base n h) := by
  rw [show base n h = (⋂ j : Fin n, {x : V n | 0 < x j}) ∩
                         {x : V n | ∑ j, x j < h} by ext; simp [base]]
  exact (isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const (continuous_apply _))).inter
    (isOpen_lt (by fun_prop) continuous_const)

theorem box {n : ℕ} (h : ℝ) :
    base n h ⊆ Icc (0 : V n) (fun _ => h) := by
  rintro v ⟨p,q⟩
  exact ⟨fun i => (p i).le, fun i => (Finset.single_le_sum (f:=v)
    (fun i _ => (p i).le) (Finset.mem_univ i)).trans q.le⟩

theorem linear_ok {n : ℕ} (c : ℝ) (d : V n) (h : ℝ) :
    IntegrableOn (linear c d) (base n h) volume := by
  have a : Continuous (linear c d) := by unfold linear; fun_prop
  exact (a.continuousOn.integrableOn_compact isCompact_Icc).mono_set (box h)

def put {n : ℕ} (x : ℝ) (v : V n) : V (n+1) := Fin.cons x v

theorem slices {n : ℕ} {h : ℝ} (x : ℝ) (v : V n) :
    put x v ∈ base (n+1) h ↔ x ∈ Ioo 0 h ∧ v ∈ base n (h-x) := by
  simp only [base,put,mem_ofPred_eq,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.sum_univ_succ,mem_Ioo]
  constructor
  · rintro ⟨⟨p,q⟩,r⟩
    have u : 0 ≤ ∑ j, v j := Finset.sum_nonneg (fun j _ => (q j).le)
    exact ⟨⟨p,by linarith⟩,q,by linarith⟩
  rintro ⟨⟨p,_⟩,q,r⟩
  exact ⟨⟨p,q⟩,by linarith⟩

theorem integrate {n : ℕ} {h : ℝ} (f : V (n+1) → ℝ)
    (hi : IntegrableOn f (base (n+1) h) volume) :
    (∫ v in base (n+1) h, f v) = ∫ x in Ioo (0:ℝ) h, ∫ y in base n (h-x), f (put x y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have m : MeasurePreserving e := (volume_preserving_piFinSuccAbove
    (fun _ : Fin (n+1) => ℝ) 0).symm _
  have t (x : ℝ) (v : V n) : e (x,v) = put x v := by
    change Fin.insertNth (α:=fun _ => ℝ) (0:Fin (n+1)) x v = _
    simp [put]
  let g := (base (n+1) h).indicator f
  have ms := (open_base (n+1) h).measurableSet
  have ig : Integrable g := (integrable_indicator_iff ms).mpr hi
  rw [← integral_indicator ms, ← m.integral_comp' g]
  change (∫ p, (g ∘ e) p ∂(volume.prod volume)) = _
  rw [integral_prod _ (m.integrable_comp_of_integrable ig),
    ←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply,t,g]
  by_cases hx : x ∈ Ioo 0 h
  · rw [indicator_of_mem hx,← integral_indicator (open_base n (h-x)).measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ base n (h-x)
    · rw [indicator_of_mem ((slices _ _).mpr ⟨hx,hy⟩),indicator_of_mem hy]
    rw [indicator_of_notMem (show put x y ∉ base (n+1) h from
      fun hi => hy ((slices _ _).mp hi).2),indicator_of_notMem hy]
  rw [indicator_of_notMem hx]
  simp [indicator,slices,hx]
