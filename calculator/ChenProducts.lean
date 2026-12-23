import ChenLocal

/-! A product box contributes a reciprocal product of positive affine
factors. A supporting affine bound justifies the vertex rule. -/
namespace Calculator.ChenBridge.Products
open Finset Filter Real
noncomputable section

/-- AM-GM in the exact tangent-plane form used for four factors. -/
theorem tangent {x y z d : ℝ}
    (a : 0 < x) (b : 0 < y) (c : 0 < z) (e : 0 < d) :
    5 ≤ x + y + z + d + (x*y*z*d)⁻¹ := by
  have ha := Real.log_le_sub_one_of_pos a
  have hb := Real.log_le_sub_one_of_pos b
  have hc := Real.log_le_sub_one_of_pos c
  have hd := Real.log_le_sub_one_of_pos e
  have hr := Real.log_le_sub_one_of_pos (by positivity : 0 < (x*y*z*d)⁻¹)
  rw [Real.log_inv,Real.log_mul (by positivity) e.ne',Real.log_mul (by positivity) c.ne',
      Real.log_mul a.ne' b.ne'] at hr
  linarith

/-- A support plane at the point (x,y,z,d). -/
theorem support {x y z d u v w k : ℝ}
    (a : 0 < x) (b : 0 < y) (c : 0 < z) (e : 0 < d)
    (r : 0 < u) (s : 0 < v) (t : 0 < w) (l : 0 < k) :
    (5 - u/x - v/y - w/z - k/d)*(2/(x*y*z*d)) ≤ 2/(u*v*w*k) := by
  have h := tangent (div_pos r a) (div_pos s b) (div_pos t c) (div_pos l e)
  have j : 5 - u/x - v/y - w/z - k/d ≤ (u/x*(v/y)*(w/z)*(k/d))⁻¹ := by linarith
  refine (mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ 2/(x*y*z*d))).trans_eq ?_
  field_simp

theorem vertices {ι : Type} (I : Finset ι) (p u v w k : ι → ℝ)
    (m : ∀ i ∈ I, 0 ≤ p i)
    (ok : ∀ i ∈ I, 0 < u i ∧ 0 < v i ∧ 0 < w i ∧ 0 < k i)
    (one : ∑ i ∈ I, p i = 1) {x y z d : ℝ}
    (a : 0 < x) (b : 0 < y) (c : 0 < z) (e : 0 < d)
    (hx : ∑ i ∈ I, p i * u i = x) (hy : ∑ i ∈ I, p i * v i = y)
    (hz : ∑ i ∈ I, p i * w i = z) (hd : ∑ i ∈ I, p i * k i = d) :
    2/(x*y*z*d) ≤ ∑ i ∈ I, p i * (2/(u i * v i * w i * k i)) := by
  calc
    _ = ∑ i ∈ I, p i * ((5 - u i/x - v i/y - w i/z - k i/d)*(2/(x*y*z*d))) := by
      simp only [←mul_assoc,←sum_mul,mul_sub,mul_div_assoc',sum_sub_distrib,
        ←sum_div,one,hx,hy,hz,hd,div_self a.ne',div_self b.ne',div_self c.ne',div_self e.ne']
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      obtain ⟨r,s,t,l⟩ := ok i hi
      exact mul_le_mul_of_nonneg_left (support a b c e r s t l) (m i hi)

/-- Cross the switch line using the larger of the two available levels. -/
theorem level {x y z : ℝ} (eq : x+y+z=1) (a : (3:ℝ)/11 ≤ x)
    (b : x ≤ y) (c : y ≤ z) :
    (z ≤ 3/8 → min (1-z) ((2+3*z)/5) = (2+3*z)/5 ∧ (2+3*y)/5 ≤ (2+3*z)/5) ∧
    (3/8 ≤ z → min (1-z) ((2+3*z)/5) = 1-z ∧ (2+3*y)/5 ≤ 1-y ∧
      ((2+3*y)/5 ≤ 1-z ↔ 2 ≤ 5*x+2*y)) ∧
    (1-z > z) ∧ (2+3*z)/5 > z ∧ (1-y > y) ∧ (2+3*y)/5 > y := by
  refine ⟨fun p => ⟨min_eq_right ?_,?_⟩,fun p => ⟨min_eq_left ?_,?_,⟨fun q => ?_,fun q => ?_⟩⟩,
    ?_,?_,?_,?_⟩ <;> linarith

/-- For 3 < s ≤ 7/2, the normalized upper linear sieve satisfies
-F'(s) = (F(s)-2 log(s-2)/(s-1))/s. These two lemmas verify the
conservative drops used by the integer grid, given only F(s) ≥ 2/s. -/
theorem first_drop {s v : ℝ} (lo : 3 < s) (hi : s ≤ 13/4) (floor : 2/s ≤ v) :
    1/8 ≤ (v-2*Real.log (s-2)/(s-1))/s := by
  have p : 0 < s-2 := by linarith
  have b : Real.log (5/4) < 9/40 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9/40) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have t := Real.log_le_sub_one_of_pos (div_pos p (by norm_num : (0:ℝ) < 5/4))
  rw [Real.log_div p.ne' (by norm_num)] at t
  have z : 2*Real.log (s-2)/(s-1) ≤ 1/5 :=
    (div_le_iff₀ (by linarith : 0 < s-1)).mpr (by linarith)
  have sp : 0 < s := by linarith
  have f : 8/13 ≤ v := le_trans ((le_div_iff₀ sp).mpr (by linarith)) floor
  exact (le_div_iff₀ sp).mpr (by linarith)

theorem second_drop {s v : ℝ} (lo : 13/4 < s) (hi : s ≤ 7/2) (floor : 2/s ≤ v) :
    1/16 ≤ (v-2*Real.log (s-2)/(s-1))/s := by
  have p : 0 < s-2 := by linarith
  have b : Real.log (3/2) < 5/12 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/12) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have t := Real.log_le_sub_one_of_pos (div_pos p (by norm_num : (0:ℝ) < 3/2))
  rw [Real.log_div p.ne' (by norm_num)] at t
  have z : 2*Real.log (s-2)/(s-1) ≤ 1/3 :=
    (div_le_iff₀ (by linarith : 0 < s-1)).mpr (by linarith)
  have sp : 0 < s := by linarith
  have f : 4/7 ≤ v := le_trans ((le_div_iff₀ sp).mpr (by linarith)) floor
  exact (le_div_iff₀ sp).mpr (by linarith)

/-- Each truncating division in the grid weights is downward. -/
theorem lower_round (a b : ℕ) (pos : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b :=
  (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)

theorem upper_round (a b : ℕ) (pos : 0 < b) :
    (a:ℝ)/b ≤ (((a+b-1)/b:ℕ):ℝ) := by
  have e := Nat.mod_add_div (a+b-1) b
  have r := Nat.mod_lt (a+b-1) pos
  have h : a ≤ (a+b-1)/b*b := by rw [mul_comm]; omega
  exact (div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr (by exact_mod_cast h)

#print axioms first_drop
#print axioms second_drop
#print axioms lower_round
#print axioms upper_round
#print axioms vertices
#print axioms level
end
end Calculator.ChenBridge.Products
