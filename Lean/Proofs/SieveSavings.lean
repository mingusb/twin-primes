module
public import SieveLeft
public import SieveRight
public import SieveUnrounded

@[expose] public section


/-! Reprice the actual integral in Ibarra (10.1). The formula from
the proof of Theorem D is an input. The lower bound on its saving,
its sign and the propagated upper coefficient are proved here. -/
namespace PrimeWindows.Benchmark.SieveDigits
open Real Finset Filter
open scoped Topology
noncomputable section


def area : ℝ := ∫ t in (0.24589:ℝ)..0.264, rate t

theorem area_floor : 0.0384326128 < area := by
  obtain ⟨i,h⟩ := leftBound
  obtain ⟨j,k⟩ := rightBound
  unfold area
  rw [← intervalIntegral.integral_add_adjacent_intervals i j]
  linarith only [h,k]

def price (C : ℝ) : ℝ :=
  exp (-eulerMascheroniConstant)/5 * (27.4829+0.016609302+5.81637*0.195422655864)
  - 2/5 * (0.02495757+C+0.008069424) + 1/10^10

theorem integral_gain : 0.00000107032 < upper - price area := by
  unfold upper price
  linarith only [area_floor]

theorem precise : price area < 3.1870248585 := by
  have l : exp (-eulerMascheroniConstant) ≤ 1/1.781072415 := by
    rw [exp_neg, one_div]
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) exp_floor).le
  unfold price
  linarith only [l,area_floor]

theorem ceiling (h : CountLimit (price area)) : CountLimit 3.1870248585 := by
  intro ε p
  filter_upwards [h ε p] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (add_le_add precise.le le_rfl) (forecast_ge x))

def adjusted (h : Cited) (q : CountLimit (price area)) : Policy :=
  ⟨3.1870248585,1.28061615562,0.345451835,K,ceiling q,chen h,usable h,h.strip⟩

theorem use_all (h : Cited) (q : CountLimit (price area)) (ps : List Policy) :
    ((adjusted h q).addAll ps).Better (cited h) := by
  obtain ⟨u,v,w,r⟩ := Policy.improves (adjusted h q) ps
  exact ⟨u.trans (by norm_num [adjusted,cited]),v,w,r⟩

theorem room (x y : ℕ) (ε : ℝ) :
    allowance 3.1870248585 0.345451835 ε x y - allowance 3.18703 0.345435 ε x y =
    0.000016835*forecast x + 0.0000051415*forecast y := by
  unfold allowance
  ring

theorem solve (h : Cited) (q : CountLimit (price area)) {ε : ℝ} (pos : 0 < ε)
    (need : QuarterBudget 3.1870248585 0.345451835 ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve_quarter (ceiling q) (usable h) pos need

set_option exponentiation.threshold 8192 in
theorem cut {y : ℕ} (big : 2^4096 ≤ y) :
    (∀ m, 1 ≤ m → m < 10 → balanceAt 3.1870248585 0.345451835 y m ≤ 0) ∧
    0.260*forecast y < balanceAt 3.1870248585 0.345451835 y 10 := by
  have b := lt_of_lt_of_le (by decide +kernel : 1 < (2:ℕ)^4096) big
  constructor
  · intro m hm lo
    apply short_scale b hm (by norm_num)
    have u : (m:ℝ) ≤ 9 := by exact_mod_cast show m ≤ 9 by omega
    linarith only [u]
  · have u := rate16 big (by decide : 1 ≤ 10) (by decide)
    norm_num at u
    unfold balanceAt allowance
    linarith only [u,forecast_gt b]

#print axioms area_floor
#print axioms integral_gain
#print axioms precise
#print axioms adjusted
#print axioms solve

end
end PrimeWindows.Benchmark.SieveDigits
