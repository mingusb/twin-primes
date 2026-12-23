module
public import PoleCover
public import RightJoint
public import DirectCredit

@[expose] public section


namespace PrimeWindows.Brun.Pole
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

open Running Endpoint Table19 PrimeWindows.checks

attribute [local irreducible] partialSum common brun
variable {d e : ℝ}

theorem allowance {u v k : ℝ} (x : u ≤ 1.834700669442)
    (z : v ≤ 0.23443714806741) (c : 0 ≤ e) (b : k ≤ v + billHigh u d e) :
    k ≤ 2.075996113596356209851500326200 + 2*(10*d+e)/999999999999999990 := by
  unfold billHigh at b
  linarith only [x,z,c,b]

theorem liable (x : Under (10^17) dFull0 d) (y : Under (10^18) dFull1 e)
    (start : highStart) (q : common ≤ 0.23443714806741) :
    (10*d+e ≤ 7765801821895 → brun < 2.0760116452) ∧
    (10*d+e ≤ 1943201821895 → brun < 2.076) ∧
    (10*d+e ≤ 201821895 → brun < 2.075996114) ∧
    (10*d+e ≤ 1821895 → brun < 2.0759961136) ∧
    (10*d+e ≤ 1895 → brun < 2.07599611359636) := by
  have i := @allowance d e (partialSum (10^17)) common brun start q y.1 (from_counts x y)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> linarith only [i,h]

/-- Both bounds use the same analytic assumptions. The finer one
uses the two additional decade sums of the locations of twin pairs. -/
theorem both_prices (w : Columns) (cover : w.Covers) {b : ℝ} (hb : minB ≤ b)
    (spec : ∀ k, Spectral b (w.total k)) (p : Prefix17)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    brun < 2.07599611359636 ∧ (Positions → brun < 2.07599610901016) := by
  have bound := series w cover hb spec
  have bnd := liable (Extra.accurate x).2 (Extra.accurate y).2
    (show highStart from p.2.trans (by norm_num)) bound
  refine ⟨bnd.2.2.2.2 (by norm_num),?_⟩
  intro v
  linarith only [tighter p v x y,bound]

theorem old_margin (w : Columns) (cover : w.Covers) {b : ℝ} (hb : minB ≤ b)
    (spec : ∀ k, Spectral b (w.total k)) (p : highStart)
    (x : Under (10^17) dFull0 d) (y : Under (10^18) dFull1 e)
    (cost : 10*d+e ≤ 7765801821895) : brun < 2.0760116452 :=
  (liable x y p (series w cover hb spec)).1 cost

theorem joint_price (w : Columns) (cover : w.Covers) {b : ℝ} (hb : minB ≤ b)
    (spec : ∀ k, Spectral b (w.total k)) (p : Prefix17)
    (x : Margin (10^17) dFull0 d) (y : Margin (10^18) dFull1 e)
    (hd : 0 ≤ d) (he : 0 ≤ e) (cost : 10*d+e ≤ 1485526895)
    (newdata : 37786380897 ≤ Extra.nPairs) :
    1.84180169704896 < brun ∧ brun < 2.075996117 := by
  have s := Extra.abs_bound x hd
  have t := Extra.abs_bound y he
  have low := Extra.improves (Extra.from_reports s.1 t.1) newdata
    (le_trans (by norm_num) p.1) cost
  have high := @allowance d e (partialSum (10^17)) common brun (p.2.trans (by norm_num))
    (series w cover hb spec) he (from_counts s.2 t.2)
  exact ⟨low,by linarith only [high,cost]⟩

#print axioms both_prices
#print axioms old_margin
#print axioms joint_price

end
end PrimeWindows.Brun.Pole
