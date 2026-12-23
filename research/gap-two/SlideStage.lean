import SlideDepth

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

variable {a : ℕ → ℝ} {δ B : ℝ}

def levelAt (δ : ℝ) (a : ℕ → ℝ) (X : ℕ) := height X (exponent δ (a X))
def stage (δ : ℝ) (a : ℕ → ℝ) (X : ℕ) := depthAt X (4+a X) (exponent δ (a X))
def toll (δ : ℝ) (a : ℕ → ℝ) (X : ℕ) (B : ℝ) := correction X (exponent δ (a X)) B

theorem parameters (m : Motion a) (d : 0 < δ) (l : δ ≤ 1/100) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ levelAt δ a X ∧ 0.49*log X ≤ log (levelAt δ a X) ∧
      2+(1/2-δ)*a X ≤ stage δ a X ∧ stage δ a X ≤ (4+a X)/2 ∧
      ∀ q ∈ baseSet X (4+a X), q < levelAt δ a X := by
  filter_upwards [m.small,eventually_gt_atTop 1,
    ((wide_one m).const_mul_atTop d).eventually (eventually_ge_atTop 100)] with X y x b
  rw [←mul_assoc] at b
  obtain ⟨p,h⟩ := y
  have r := (exponent_range p h d l).1
  have w := height_bounds x p h d l b
  have u := depth_bounds x p h d l b
  have t : (1:ℝ) < X := Nat.one_lt_cast.mpr x
  have k := (mul_le_mul_of_nonneg_right r (Real.log_pos t).le).trans w.1
  have z := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<0.49) (Real.log_pos t)) k
  have j : 1 < levelAt δ a X := Nat.one_lt_cast.mp ((Real.log_pos_iff (by positivity)).mp z)
  refine ⟨j,k,u.1,u.2,?_⟩
  intro q i
  have v : 1 < rad X (4+a X) + 1 := lt_add_of_pos_left _ (Chen.ep _ _)
  have e : 1 < depthAt X (4+a X) (exponent δ (a X)) := by
    linarith only [u.1,mul_pos (by linarith only [l] : 0 < 1/2-δ) p]
  rw [depthAt,one_lt_div (Real.log_pos v)] at e
  have f : rad X (4+a X)+1 < (levelAt δ a X:ℝ) :=
    (Real.log_lt_log_iff (zero_lt_one.trans v) (Nat.cast_pos.mpr (by omega))).mp e
  exact Nat.cast_lt.mp ((le_add_of_le_of_nonneg
    ((Barrier.head_iff (Chen.ep _ _).le).mp i).2.1 zero_le_one).trans_lt f)

theorem level_growth (m : Motion a) (d : 0 < δ) (l : δ ≤ 1/100) :
    Tendsto (fun X => log (levelAt δ a X)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (logX.const_mul_atTop (by norm_num : (0:ℝ)<0.49))
  exact (parameters m d l).mono (fun _ u => u.2.1)

theorem correction_small (m : Motion a) (d : 0 < δ) (l : δ ≤ 1/100)
    {η : ℝ} (e : 0 < η) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, toll δ a X B ≤ η * a X := by
  filter_upwards [m.small,parameters m d l,eventually_gt_atTop 1,
    m.wide.eventually (eventually_ge_atTop ((|B|/η)^3/0.49))] with X g w x u
  have y := g.1
  have k : 0 < log (levelAt δ a X) :=
    Real.log_pos (Nat.one_lt_cast.mpr w.1)
  have r : |B|/η ≤ a X * log (levelAt δ a X)^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,←Real.rpow_mul_natCast k.le]
    norm_num
    linarith only [(div_le_iff₀ (by norm_num : (0:ℝ)<0.49)).mp u,
      mul_le_mul_of_nonneg_left w.2.1 (pow_pos y 3).le]
  change B * log (levelAt δ a X)^(-(1/3:ℝ)) ≤ _
  rw [Real.rpow_neg k.le,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [le_abs_self B,(div_le_iff₀ e).mp r]

#print axioms parameters
#print axioms level_growth
#print axioms correction_small
end
end GapTwo.Slide
