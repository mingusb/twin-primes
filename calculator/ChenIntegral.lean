import ChenSum
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual integrals for the finite patches of the two corrections.
Every cube is open, and interiors of distinct cubes are disjoint. -/
namespace Calculator.ChenBridge.Mesh
open Calculator.ChenGrid Chambers Decode MeasureTheory Set
noncomputable section

abbrev Point := ℝ × ℝ × ℝ
def side (i : ℕ) := Ioo ((i:ℝ)/896) (((i:ℝ)+1)/896)
def closedSide (i : ℕ) := Icc ((i:ℝ)/896) (((i:ℝ)+1)/896)
def cube (p : Key) := side p.1 ×ˢ side p.2.1 ×ˢ side p.2.2
def closedCube (p : Key) := closedSide p.1 ×ˢ closedSide p.2.1 ×ˢ closedSide p.2.2

theorem measurable (p : Key) : MeasurableSet (cube p) :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

theorem compact (p : Key) : IsCompact (closedCube p) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem closed_cover (p : Key) : cube p ⊆ closedCube p :=
  Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem side_iff (i : ℕ) (v : ℝ) : v ∈ side i ↔ i < 896*v ∧ 896*v < i+1 := by
  simp only [side,mem_Ioo,div_lt_iff₀' (by norm_num : (0:ℝ)<896),
    lt_div_iff₀' (by norm_num : (0:ℝ)<896)]

theorem coordinates {x : Point} {p : Key} (hx : x ∈ cube p) :
    Box p.1 p.2.1 p.2.2 x.1 x.2.1 x.2.2 := by
  simp only [cube,mem_prod,side_iff] at hx
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := hx
  exact ⟨a,b,c,d,e,f⟩

theorem unique {i j : ℕ} {x : ℝ} (h : x ∈ side i) (k : x ∈ side j) : i=j := by
  rw [side_iff] at h k
  rcases lt_trichotomy i j with a|a|a
  · have l : i+1 ≤ j := a
    rify at l
    linarith
  · exact a
  · have l : j+1 ≤ i := a
    rify at l
    linarith

theorem disjoint (s : Set Key) : s.PairwiseDisjoint cube := by
  apply Set.pairwiseDisjoint_iff.mpr
  rintro ⟨i,j,k⟩ _ ⟨l,m,n⟩ _ ⟨x,a,b⟩
  have e : i=l := unique a.1 b.1
  have f : j=m := unique a.2.1 b.2.1
  have g : k=n := unique a.2.2 b.2.2
  subst l m n
  rfl

theorem side_length (n : ℕ) : volume.real (side n) = 1/896 := by
  unfold side
  rw [Real.volume_real_Ioo]
  exact max_eq_left (by linarith) |>.trans (by ring)

theorem volume_cube (p : Key) : volume.real (cube p) = 1/(896:ℝ)^3 := by
  rw [cube,Measure.real_def,Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.prod_prod,
      Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul]
  simp only [← Measure.real_def,side_length]
  norm_num

def integrand (F : ℝ → ℝ) (a : Bool) (d : ℝ) (x : Point) :=
  Chambers.density F a d x.1 x.2.1 x.2.2

theorem integrable {F : ℝ → ℝ} (cf : Continuous F) {a : Bool} {p : Key}
    (ix : Index a p.1 p.2.1 p.2.2) (d : ℝ) : IntegrableOn (integrand F a d) (cube p) := by
  apply IntegrableOn.mono_set _ (closed_cover p)
  apply ContinuousOn.integrableOn_compact (compact p)
  intro x hx
  have ip : 0 < p.1 := lt_of_lt_of_le (by split <;> decide) ix.low
  have kp : 0 < p.2.2 := ix.pos
  have jp : 0 < p.2.1 := kp.trans ix.order
  have t : 0 < x.1 := lt_of_lt_of_le (by positivity : (0:ℝ)<p.1/896) hx.1.1
  have u : 0 < x.2.1 := lt_of_lt_of_le (by positivity : (0:ℝ)<p.2.1/896) hx.2.1.1
  have v : 0 < x.2.2 := lt_of_lt_of_le (by positivity : (0:ℝ)<p.2.2/896) hx.2.2.1
  apply ContinuousAt.continuousWithinAt
  unfold integrand Chambers.density dropAt residue
  cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    fun_prop (disch := positivity)

def step (a : Bool) (p : Key) := increment a p.1 p.2.1 p.2.2

structure Legal (a : Bool) (s : Finset Key) (d : Key → ℝ) : Prop where
  separate : (s : Set Key).PairwiseDisjoint cube
  interior : ∀ p ∈ s, ∀ x ∈ cube p, Inside a x.1 x.2.1 x.2.2
  positive : ∀ p ∈ s, 0 < d p
  levels : ∀ p ∈ s, Valid a p.1 p.2.1 p.2.2 (d p)

theorem legal (a : Bool) : Legal a (patch a) (step a) := by
  refine ⟨disjoint _,fun p hp _ hx => inside (index hp) (coordinates hx),?_,?_⟩
  · intro p hp
    exact div_pos (Nat.cast_pos.mpr (positive_step (Finset.mem_filter.mp hp).2)) (by norm_num)
  · exact fun p hp => selected (positive_step (Finset.mem_filter.mp hp).2)

def correction (F : ℝ → ℝ) (a : Bool) (s : Finset Key) (d : Key → ℝ) :=
  ∑ p ∈ s, ∫ x in cube p, integrand F a (d p) x

variable {F : ℝ → ℝ} {a : Bool} {p : Key}

theorem box_integral (cf : Continuous F) (rule : Decay.Law F) (h : p ∈ patch a) :
    credit (amount a p) ≤ ∫ x in cube p, integrand F a (step a p) x := by
  have ix := index h
  have m : volume (cube p) ≠ ⊤ :=
    ne_of_lt ((measure_mono (closed_cover p)).trans_lt (compact p).measure_lt_top)
  calc
    _ = ∫ _x in cube p, credit (amount a p) * (896:ℝ)^3 := by
      rw [setIntegral_const,volume_cube,smul_eq_mul]
      ring
    _ ≤ _ := setIntegral_mono_on (integrableOn_const m) (integrable cf ix _) (measurable p)
      fun _ hx => pointwise rule ix (coordinates hx)

theorem integral_lower (cf : Continuous F) (rule : Decay.Law F) (a : Bool) :
    credit (total a) ≤ correction F a (patch a) (step a) := by
  rw [←patch_credit]
  exact Finset.sum_le_sum fun _ hp => box_integral cf rule hp

theorem grid_lower (cf : Continuous F) (rule : Decay.Law F) :
    gridGain ≤ correction F true (patch true) (step true) +
        correction F false (patch false) (step false) := by
  have h := (cplus (total true) (total false)).trans_le
    (add_le_add (integral_lower cf rule true) (integral_lower cf rule false))
  simp only [total,ite_true,Bool.false_eq_true,ite_false,credit] at h
  unfold gridGain
  exact h

theorem exact_lower (cf : Continuous F) (rule : Decay.Law F) :
    (95991267495841142:ℝ)/1152921504606846976 ≤
      correction F true (patch true) (step true) +
      correction F false (patch false) (step false) := by
  rw [←grid_value]
  exact grid_lower cf rule

#print axioms legal
#print axioms exact_lower

end
end Calculator.ChenBridge.Mesh
