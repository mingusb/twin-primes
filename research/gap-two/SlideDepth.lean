import SlideSupport

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open GapTwo.Linear (expected payoff depthAt weights)
noncomputable section

variable {X : ℕ} {a δ : ℝ}

theorem edge_bounds (x : 1 < X) (p : 0 < a) :
    log X ≤ (4+a)*log (rad X (4+a)+1) ∧
    (4+a)*log (rad X (4+a)+1) ≤ log X + 10 + a := by
  have y : 1 < (X:ℝ) := Nat.one_lt_cast.mpr x
  have z := lt_trans zero_lt_one y
  have g := Chen.ep X (1/(4+a))
  change 0 < rad X (4+a) at g
  have u : 1 ≤ rad X (4+a) := Real.one_le_rpow (yp X).le (by positivity)
  have r : log X ≤ log (Y X) := Real.log_le_log z (Nat.cast_le.mpr
    (show X ≤ Y X by unfold Y;omega))
  have s : log (Y X) ≤ log X + 4 := by
    have v := Real.log_le_log (Chen.yp0 X)
      (by exact_mod_cast (show Y X ≤ 4*X by unfold Y;omega) : (Y X:ℝ) ≤ 4*X)
    rw [Real.log_mul (by norm_num) z.ne'] at v
    linarith only [v,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have i : (4+a)*log (rad X (4+a)) = log (Y X) := by
    rw [rad,Chen.elog]
    field_simp
  have f := Real.log_le_log (by positivity : 0 < rad X (4+a)+1)
    (by linarith : rad X (4+a)+1 ≤ 2*rad X (4+a))
  rw [Real.log_mul (by norm_num) g.ne'] at f
  constructor
  · exact r.trans (i.symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log g (by linarith)) (by positivity)))
  linarith only [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 4+a),i,s,
    mul_lt_mul_of_pos_right Real.log_two_lt_d9 (by positivity : 0 < 4+a),p]

theorem height_bounds (x : 1 < X) (p : 0 < a) (h : a ≤ 1) (d : 0 < δ) (l : δ ≤ 1/100)
    (j : 100 ≤ δ*a*log X) :
    exponent δ a * log X ≤ log (height X (exponent δ a)) ∧
      log (height X (exponent δ a)) ≤ log X / 2 := by
  have y : 1 < (X:ℝ) := Nat.one_lt_cast.mpr x
  have t := lt_trans zero_lt_one y
  have u : 1 ≤ (X:ℝ)^(exponent δ a) :=
    Real.one_le_rpow y.le (le_trans (by norm_num) (exponent_range p h d l).1)
  have b : (X:ℝ)^(exponent δ a) ≤ height X (exponent δ a) ∧
      (height X (exponent δ a):ℝ) ≤ 2*(X:ℝ)^(exponent δ a) := by
    unfold height
    push_cast
    exact ⟨(Nat.lt_floor_add_one _).le,by linarith only [u,Nat.floor_le (zero_le_one.trans u)]⟩
  have k := Real.log_le_log (by positivity) b.1
  have r := Real.log_le_log ((zero_lt_one.trans_le u).trans_le b.1) b.2
  rw [Real.log_rpow t] at k
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow t] at r
  refine ⟨k,?_⟩
  unfold exponent at r ⊢
  linarith only [r,j,Real.log_two_lt_d9]

theorem depth_bounds (x : 1 < X) (p : 0 < a) (h : a ≤ 1) (d : 0 < δ) (l : δ ≤ 1/100)
    (j : 100 ≤ δ*a*log X) :
    2+(1/2-δ)*a ≤ depthAt X (4+a) (exponent δ a) ∧
      depthAt X (4+a) (exponent δ a) ≤ (4+a)/2 := by
  have g := edge_bounds x p
  obtain ⟨u,v⟩ := height_bounds x p h d l j
  have y := Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X)
  have z := Chen.ep X (1/(4+a))
  change 0 < rad X (4+a) at z
  have t := Real.log_pos (by linarith : 1 < rad X (4+a)+1)
  have k : 2+(1/2-δ)*a ≤ 3 := by linarith only [p,h,mul_pos d p]
  have f := mul_le_mul_of_nonneg_left g.2
    (by linarith only [p,mul_le_mul_of_nonneg_right l p.le] : 0 ≤ 2+(1/2-δ)*a)
  have c : (2+(1/2-δ)*a)*(10+a) ≤ 33 :=
    (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 10+a)).trans (by linarith)
  have w := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 4+a)
  unfold exponent at w
  rw [depthAt,le_div_iff₀ t,div_le_iff₀ t]
  refine ⟨?_,by linarith only [g.1,v]⟩
  rw [←mul_le_mul_iff_right₀ (by positivity : 0 < 4+a)]
  unfold exponent
  linarith only [f,c,w,j,mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ δ*a*log X)]

#print axioms edge_bounds
#print axioms height_bounds
#print axioms depth_bounds
end
end GapTwo.Slide
