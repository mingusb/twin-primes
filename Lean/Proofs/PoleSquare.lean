module
public import PoleScale

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

def edge : ℝ := 0.009068932773
def leak : ℝ := 0.0000000001
def lowEta : ℝ := 2.16805922
def k : ℝ := 4*(edge+leak)/(V+lowEta)

theorem base_square {t : ℝ} (ht : 0 ≤ t) :
    (U+t)^3 ≤ (V+t)*(V+t+lowEta)^2 := by
  rw [← sub_nonneg]
  have e : (V+t)*(V+t+lowEta)^2-(U+t)^3 =
      883111/25000000*t^2 + 4002404619337521/2500000000000000*t +
      2929789249365899/2500000000000000000 := by
    unfold V U lowEta
    ring
  rw [e]
  positivity

theorem chord {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    1 ≤ (1+eps*y)*(1-k*y)^2 := by
  have p : 1 ≤ (1+eps)*(1-k)^2 := by norm_num [k,edge,leak,lowEta,V,eps]
  have h : 0 ≤ 2*eps*k-k^2-eps*k^2*(y+1) := by
    norm_num [k,edge,leak,lowEta,V,eps]
    linarith
  linarith only [mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy')) h,
    mul_nonneg hy (sub_nonneg.mpr p)]

theorem safe {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ (V+t+lowEta)*(1-k*y) ∧
    (V+t+lowEta)*(1-k*y) ≤ V+t+eta-4*(edge+leak)*y := by
  have v : 0 ≤ 1-k*y := by norm_num [k,V,edge,leak,lowEta]; linarith only [hy']
  have u : (V+lowEta)*k = 4*(edge+leak) := by norm_num [k,edge,leak,V,lowEta]
  have a : lowEta ≤ eta := eta_bounds.1
  have p : 0 < k := by norm_num [k,edge,leak,V,lowEta]
  have hv : 0 < V+t+lowEta := by unfold V lowEta; positivity
  exact ⟨mul_nonneg hv.le v,by linarith only [a,congrArg (fun z => z*y) u, mul_nonneg (mul_nonneg ht p.le) hy]⟩

theorem polynomial {t y H : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (q : V+t+eta-4*(edge+leak)*y ≤ H) :
    0 ≤ H ∧ (U+t)^3 ≤ (V+t)*(1+eps*y)*H^2 := by
  obtain ⟨a,b⟩ := safe ht hy hy'
  have l := b.trans q
  have vp : 0 < V+t := by unfold V; positivity
  have ep : 0 < eps := by norm_num [eps]
  refine ⟨a.trans l,?_⟩
  calc
    _ ≤ (V+t)*(V+t+lowEta)^2 := base_square ht
    _ ≤ (V+t)*(V+t+lowEta)^2 * ((1+eps*y)*(1-k*y)^2) :=
      le_mul_of_one_le_right (by positivity) (chord hy hy')
    _ = (V+t)*(1+eps*y)*((V+t+lowEta)*(1-k*y))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a l 2) (by positivity)

def scale (b t : ℝ) := 16/b^2*(V+t)*((1+eps*exp (-t/8))/(U+t)^3)

/-- If the principal sieve square is bounded below using the
weight-sum estimate and a tail loss, a twin gets its full weight. -/
theorem unit_price {t b G S : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (g : (V+t+eta)/4-edge*exp (-t/8) ≤ G/b)
    (hs : (G-leak*b*exp (-t/8))^2 ≤ S) :
    1 ≤ scale b t * S := by
  have e : exp (-t/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have x := (polynomial ht (exp_pos _).le e
    (H:=4*(G/b-leak*exp (-t/8))) (by linarith only [g])).2
  have hp : 0 < U+t := add_pos_of_pos_of_nonneg U0 ht
  have vp : 0 < V+t := by unfold V; positivity
  have ep : 0 < eps := by norm_num [eps]
  have p : 0 ≤ scale b t := by unfold scale; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hs p)
  unfold scale
  field_simp at x ⊢
  linarith only [x]

#print axioms unit_price

end
end PrimeWindows.Brun.Pole
