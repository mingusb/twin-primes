module
public import GroupVolume
public import GroupGain

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def share (t : Tet) (x : V 3) :=
  (∑ i, bary x i*(t.score (t.corners i):ℝ))/(t.L:ℝ)

variable {g : Tag} {t : Tet} {x : V 3}

theorem Fits.budget (ok : Fits g t) (hx : x ∈ base 3 1) :
    eval t.weights (vector t.chart x) ≤ (t.cap:ℝ) := by
  rw [ok.toReal,div_le_iff₀ (by exact_mod_cast ok.L : (0:ℝ) < t.L)]
  calc
    _ ≤ ∑ i, bary x i*((t.cap:ℝ)*t.L) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast ok.bound i) (weights_pos hx i).le
    _ = _ := by rw [← Finset.sum_mul,weights,one_mul]

theorem Fits.share_pos (ok : Fits g t) (hx : x ∈ base 3 1) : 0 ≤ share t x :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (weights_pos hx i).le
    (by exact_mod_cast ok.gain i)) (by exact_mod_cast ok.L.le)

theorem Fits.share_side (ok : Fits g t) (hx : x ∈ base 3 1) (p : Row)
    (hp : ∀ i, t.score (t.corners i) ≤ dot p (t.corners i)) :
    share t x ≤ eval p (vector t.chart x) := by
  rw [ok.toReal]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hp i) (weights_pos hx i).le)
    (by exact_mod_cast ok.L.le)

theorem Fits.win (ok : Fits g t) (hx : x ∈ base 3 1) :
    131/2000 * share t x ≤ chosen (vector t.chart x) := by
  apply le_trans _ (pick _ t.index)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_max_of_le_right
  apply le_min
  · have h := ok.share_side hx (lo t.index) (fun _ => min_le_left _ _)
    simp [lo] at h
    linarith only [h]
  · have h := ok.share_side hx (hi t.index) (fun _ => min_le_right _ _)
    simp [hi] at h
    linarith only [h]

#print axioms Fits.win
end
end Calculator.GroupPrice
