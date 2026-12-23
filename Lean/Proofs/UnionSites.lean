module
public import DisjointPack
public import UnionRounding

@[expose] public section


namespace PrimeWindows.Regions.UnionPrice
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1300000


abbrev Pt := ℝ × ℝ
def body (p : Pt) := credit p.1 p.2 / (p.1 * p.2 * (1 - p.1 - p.2))

def region (a b q : ℕ) : Set Pt :=
  {p | (a:ℝ) < N*p.1 ∧ N*p.1 < b ∧ (q:ℝ) < N*p.2 ∧ p.1 < p.2 ∧ p.1+2*p.2 < 1}

def side (i : ℕ) : Set ℝ := Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N)
def box (i j : ℕ) := side i ×ˢ side j
def strip (a b q i : ℕ) := region a b q ∩ {p | p.1 ∈ side i}
def big : Set Pt := Icc ((1/12,1/12) : Pt) (1/3,1/2) ∩ {p | p.1+p.2 ≤ 11/12}

theorem closed : IsCompact big :=
  isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

theorem embed {a b q : ℕ} (ha : 420 ≤ a) (hb : b ≤ 1680) : region a b q ⊆ big := by
  rintro ⟨x,y⟩ ⟨l,h,_,r,u⟩
  have a' : (420:ℝ) ≤ a := by exact_mod_cast ha
  have b' : (b:ℝ) ≤ 1680 := by exact_mod_cast hb
  norm_num [N] at l h r u
  change (((1/12:ℝ) ≤ x ∧ 1/12 ≤ y) ∧ (x ≤ 1/3 ∧ y ≤ 1/2)) ∧ x+y ≤ 11/12
  exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,by linarith⟩

theorem pos {p : Pt} (h : p ∈ big) : 0 < p.1 ∧ 0 < p.2 ∧ 0 < 1-p.1-p.2 ∧ 0 < low p.1 p.2 := by
  change (((1/12:ℝ) ≤ p.1 ∧ 1/12 ≤ p.2) ∧ (p.1 ≤ 1/3 ∧ p.2 ≤ 1/2)) ∧
    p.1+p.2 ≤ 11/12 at h
  obtain ⟨⟨⟨a,b⟩,⟨c,_⟩⟩,h⟩ := h
  refine ⟨by linarith,by linarith,by linarith,lt_of_lt_of_le ?_ (le_max_left _ _)⟩
  exact lt_min (by linarith) (by linarith)

theorem positive_body {p : Pt} (h : p ∈ big) : 0 ≤ body p := by
  obtain ⟨a,b,c,_⟩ := pos h
  exact div_nonneg (positive _ _) (by positivity)

theorem complete : IntegrableOn body big volume := by
  apply ContinuousOn.integrableOn_compact closed
  intro p hp
  obtain ⟨a,b,c,v⟩ := pos hp
  have hp' : 0 ≤ hplus p.1 p.2 := le_max_right _ _
  have lc : Continuous (fun q : Pt => low q.1 q.2) := by unfold low tmax d; fun_prop
  have dc : Continuous (fun q : Pt => hplus q.1 q.2) := by unfold hplus high low tmax d e; fun_prop
  apply ContinuousAt.continuousWithinAt
  unfold body credit psi
  fun_prop (disch := positivity)

theorem side_ok {x : ℝ} {i : ℕ} :
    x ∈ side i ↔ (i:ℝ) < N*x ∧ N*x < (i:ℝ)+1 := by
  have hn : (0:ℝ) < N := by norm_num [N]
  rw [side,mem_Ioo,div_lt_iff₀ hn,lt_div_iff₀ hn,mul_comm x]

theorem same {x : ℝ} {i j : ℕ} (a : x ∈ side i) (b : x ∈ side j) : i=j := by
  rw [side_ok] at a b
  rcases lt_trichotomy i j with u|u|u
  · have p : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from u)
    linarith
  · exact u
  have p : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from u)
  linarith

theorem measurable (a b q : ℕ) : MeasurableSet (region a b q) := by
  unfold region
  simp only [ofPred_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) (by fun_prop)))))

theorem box_volume (i j : ℕ) : volume.real (box i j) = (1:ℝ)/N^2 := by
  have h (n : ℕ) : volume.real (side n) = 1/(N:ℝ) := by
    rw [side,Real.volume_real_Ioo,max_eq_left]
    · ring
    norm_num [N]
    linarith
  rw [box,Measure.real_def,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,ENNReal.toReal_mul]
  simp only [← Measure.real_def,h]
  ring
