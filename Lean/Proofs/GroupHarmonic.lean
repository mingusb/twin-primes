module
public import GroupShare

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

theorem four_mul (a b c d r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a+b+c+d ≤ r) : 256*(a*b*c*d) ≤ r^4 := by
  have f (u v : ℝ) : 4*(u*v) ≤ (u+v)^2 := by nlinarith [sq_nonneg (u-v)]
  have p := mul_le_mul (f a b) (f c d) (by positivity) (by positivity)
  have q := pow_le_pow_left₀ (by positivity) (f (a+b) (c+d)) 2
  calc
    _ ≤ (a+b+c+d)^4 := by linarith only [p,q]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 4

def scale (t : Tet) : ℝ := 131/2000 * (256*(prod t.weights : ℝ)/(t.cap:ℝ)^4)
def vertex (t : Tet) (i : Fin 4) := scale t*(t.score (t.corners i):ℝ)/(t.L:ℝ)
variable {g : Tag} {t : Tet} {x : V 3}

theorem Fits.limit (ok : Fits g t) (hx : x ∈ base 3 1) :
    let y := vector t.chart x
    256*(prod t.weights:ℝ)*(y 0*y 1*y 2*rest y) ≤ (t.cap:ℝ)^4 := by
  have hy : vector t.chart x ∈ room := in_room g (ok.inside ⟨x,hx,rfl⟩)
  obtain ⟨u,v,w,z⟩ := pos_all hy
  have p := ok.budget hx
  unfold eval at p
  have h := four_mul _ _ _ _ _ (mul_pos (by exact_mod_cast ok.a) u).le
    (mul_pos (by exact_mod_cast ok.b) v).le (mul_pos (by exact_mod_cast ok.c) w).le
    (mul_pos (by exact_mod_cast ok.d) z).le p
  dsimp only [prod]
  push_cast
  linarith only [h]

theorem mix_vertex (t : Tet) (x : V 3) : mix (vertex t) x = scale t * share t x := by
  unfold mix vertex share
  rw [← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Fits.pays (ok : Fits g t) (hx : x ∈ base 3 1) :
    mix (vertex t) x ≤ price (vector t.chart x) := by
  have hy : vector t.chart x ∈ room := in_room g (ok.inside ⟨x,hx,rfl⟩)
  obtain ⟨u,v,w,z⟩ := pos_all hy
  have pc : 0 < (t.cap:ℝ) := by exact_mod_cast ok.cap
  rw [mix_vertex,price, le_div_iff₀ (by positivity)]
  apply le_trans _ (ok.win hx)
  let y := vector t.chart x
  have q : 256*(prod t.weights:ℝ)/(t.cap:ℝ)^4*(y 0*y 1*y 2*rest y) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    exact ok.limit hx
  have r := mul_le_mul_of_nonneg_left q
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 131/2000) (ok.share_pos hx))
  unfold scale
  unfold y at r
  linarith only [r]

#print axioms Fits.pays
end
end Calculator.GroupPrice
